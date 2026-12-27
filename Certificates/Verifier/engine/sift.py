"""Generate or check compact ternary assignments on any batch of c4 output.
Proof prerequisites: bulk/verify.py and stronger/verify.py on the exact JSON files.
"""

import json, sys, hashlib, subprocess, argparse, lzma
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from stronger.filter import evaluate, require, LIMIT

ALPH = 3**25


def models():
    tables = [json.loads((ROOT / "stronger/third.json").read_text())]
    for k in (1, 2):
        data = json.loads((ROOT / f"bulk/table{k}.json").read_text())
        tables.append(
            dict(base=data["base"][0], C=[0] * 6, D=data["vertex"], T=data["face"])
        )
    return tables


def readparts(folder, lo, hi):
    rows = []
    for i in range(lo, hi):
        lines = (folder / f"m{i:04}.out").read_text().splitlines()
        require(len(lines) < 100000, "increase index stride")
        for n, line in enumerate(lines):
            v, word = line.split()
            require(v == "25" and len(word) == 162, "invalid output row")
            rows.append((100000 * i + n, word))
    return rows


def rawtext(rows):
    return "".join(f"{i} {word}\n" for i, word in rows)


def lookup(choices, rawtables, rows):
    require(len(choices) == len(rows), "wrong witness count")
    result = []
    hist = [0] * len(rawtables)
    for (i, w), key in zip(rows, choices):
        if not key:
            result.append((i, w))
            continue
        tid, code = divmod(key - 1, ALPH)
        require(tid < len(rawtables), "invalid table")
        labs = ""
        for _ in range(25):
            code, v = divmod(code, 3)
            labs += str(v)
        raw = rawtables[tid]
        require(evaluate(raw, w, labs) + raw.get("base", 0) >= 0, "invalid label bound")
        hist[tid] += 1
    return hist, result


def search(rows, tables, starts, jobs):
    candidates = list(range(len(rows)))
    keys = [0] * len(rows)
    with TemporaryDirectory() as root:
        exe = Path(root) / "find"
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-O3",
                "-march=native",
                str(ROOT / "stronger/seek.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        for t, raw in enumerate(tables):
            base = raw.get("base", 0)
            rates = [base - LIMIT] + raw["D"] + raw["C"] + raw["T"]

            def work(indices):
                text = (
                    " ".join(map(str, rates))
                    + "\n"
                    + "".join(rows[j][1] + "\n" for j in indices)
                )
                proc = subprocess.run(
                    [exe, str(starts)],
                    input=text,
                    text=True,
                    capture_output=True,
                    check=True,
                )
                lines = proc.stdout.splitlines()
                require(len(lines) == len(indices), "bad response")
                for i, lab in zip(indices, lines):
                    if lab != "-":
                        keys[i] = (
                            1 + t * ALPH + sum(int(a) * 3**j for j, a in enumerate(lab))
                        )

            with ThreadPoolExecutor(jobs) as pool:
                list(pool.map(work, (candidates[i::jobs] for i in range(jobs))))
            candidates = [i for i in candidates if not keys[i]]
            print("remaining after table", t + 1, len(candidates), flush=True)
    return keys


def verify(folder, lo, hi, witness, starts=0, jobs=1):
    rows = readparts(folder, lo, hi)
    tables = models()
    sha = hashlib.sha256(rawtext(rows).encode()).digest()
    if starts:
        keys = search(rows, tables, starts, jobs)
        hist, result = lookup(keys, tables, rows)
        packed = sha + b"".join(k.to_bytes(6, "little") for k in keys)
        witness.write_bytes(lzma.compress(packed))
    data = lzma.decompress(witness.read_bytes())
    require(data[:32] == sha and len(data) == 32 + 6 * len(rows), "wrong batch")
    keys = [int.from_bytes(data[i : i + 6], "little") for i in range(32, len(data), 6)]
    hist, result = lookup(keys, tables, rows)
    print(
        f"{lo} through {hi - 1}, input {len(rows)}, exclusions {hist}, remaining {len(result)}",
        flush=True,
    )
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder", type=Path)
    ap.add_argument("lo", type=int)
    ap.add_argument("hi", type=int)
    ap.add_argument("witness", type=Path)
    ap.add_argument("remaining", type=Path)
    ap.add_argument("--find", type=int, default=0)
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    remaining = verify(
        args.folder, args.lo, args.hi, args.witness, args.find, args.jobs
    )
    args.remaining.write_text(rawtext(remaining))
