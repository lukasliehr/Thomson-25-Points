"""One shared price table for the residual graphs of engine/first.sh."""

from argparse import ArgumentParser
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from stronger.filter import parse, require

DIGEST = "ff82412b682495a3abd80cefcaaba730720963d53d28e2dcb4836fe8ce9fb3cf"
LIMIT = 2438127603


def snapshot():
    # Reconstruct engine/first.py's output from the saved census after its proof.
    data = json.loads(lzma.decompress((ROOT / "run/census.xz").read_bytes()))
    ledger = json.loads((ROOT / "run/census.json").read_text())
    require(
        set(data) == set(ledger) == {"high"} | {f"m{i:04}" for i in range(512)},
        "incorrect partition",
    )
    for k, s in data.items():
        require(hashlib.sha256(s.encode()).hexdigest() == ledger[k]["sha256"], k)
    taken = {
        row.split()[0] for row in (ROOT / "stronger/high.txt").read_text().splitlines()
    }
    high = []
    for i, line in enumerate(data["high"].splitlines()):
        n, w = line.split()
        require(n == "25", "size")
        if w not in taken:
            high.append(f"{i} {w}\n")
    mixed = []
    for a in range(0, 512, 128):
        block = []
        for j in range(a, a + 128):
            for i, line in enumerate(data[f"m{j:04}"].splitlines()):
                n, w = line.split()
                require(n == "25" and i < 100000, "size or numbering")
                block.append(f"{100000 * j + i} {w}\n")
        raw = lzma.decompress((ROOT / f"run/mixed{a:03}.colors.xz").read_bytes())
        require(
            raw[:32] == hashlib.sha256("".join(block).encode()).digest()
            and len(raw) == 32 + 6 * len(block),
            "mixed input mismatch",
        )
        for j, line in enumerate(block):
            if raw[32 + 6 * j : 38 + 6 * j] == bytes(6):
                mixed.append(line)
    return "".join(high), "".join(mixed)


def inputs(path):
    if path:
        h, m = ((path / (name + ".txt")).read_text() for name in ("high", "mixed"))
    else:
        h, m = snapshot()
    require(hashlib.sha256((h + m).encode()).hexdigest() == DIGEST, "wrong list")
    first = h.splitlines()
    second = m.splitlines()
    require((len(first), len(second)) == (1458, 9931), "wrong input counts")
    return first + second


def signature(face, labels, n):
    a, b = face
    return tuple(sorted(n * labels[i] + labels[j] for i, j in zip(a, b)))


def prices(rows, model, jobs):
    n, tol, coeff = model["n"], model["tol"], model["coeff"]
    require(type(n) is int and 2 <= n <= 9, "color count")
    require(type(tol) is int and 1 <= tol <= 300, "tolerance")
    p = n * (n + 1) // 2
    require(
        len(coeff) == 14 * n + 15 * p + 14 * p * p
        and all(type(x) is int and abs(x) <= 2**27 for x in coeff),
        "price data",
    )
    keys = sorted({signature(face, lab, n) for _, faces, lab in rows for face in faces})
    data = (
        f"{n} {jobs} {tol}\n"
        + " ".join(map(str, coeff))
        + f"\n{len(keys)}\n"
        + "".join(f"{u} {v} {w}\n" for u, v, w in keys)
    )
    print(n, "colors and", len(keys), "distinct face prices", flush=True)
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "prices"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                "-pthread",
                str(HERE / "prices.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        result = subprocess.check_output([exe], text=True, input=data)
    raw = list(map(int, result.split()))
    require(len(raw) == n + 3 * p + len(keys) + 2, "wrong price count")
    print(raw[-2], "triangle boxes,", raw[-1], "nonedge intervals", flush=True)
    vertex = raw[:n]
    pairs = raw[n : n + 3 * p]
    faces = dict(zip(keys, raw[n + 3 * p : -2], strict=True))
    return vertex, pairs, faces


def evaluate(rows, model, jobs):
    vertex, pair, face = prices(rows, model, jobs)
    n = model["n"]
    low = None
    for word, triangles, lab in rows:
        adjacency = [set(ord(a) - 97 for a in row) for row in word.split(",")]
        value = sum(vertex[c] for c in lab)
        for tri in triangles:
            value += face[signature(tri, lab, n)]
        count = 0
        for i, ring in enumerate(adjacency):
            two = set().union(*(adjacency[j] for j in ring))
            three = set().union(*(adjacency[j] for j in two))
            for j in range(i):
                if j in ring:
                    continue
                k = 0 if j in two else 1 if j in three else 2
                a, b = sorted((lab[i], lab[j]))
                value += pair[3 * (b * (b + 1) // 2 + a) + k]
                count += 1
        require(count == 231, "wrong nonedge count")
        require(value * 10**7 > LIMIT * (1 << 42), "unresolved graph " + word)
        low = min(value, low) if low is not None else value
    print("Smallest excluded lower bound", f"{low}/2^42", flush=True)


def check(args):
    lines = inputs(args.residual)
    proof = json.loads(lzma.decompress((HERE / "table.xz").read_bytes()))
    labels = proof.pop("labels")
    require(len(labels) == len(lines), "incorrect witness count")
    n = proof["n"]
    rows = []
    left = {"high": [], "mixed": []}
    for i, (line, lab) in enumerate(zip(lines, labels)):
        if not lab:
            left["high" if i < 1458 else "mixed"].append(line)
            continue
        require(
            isinstance(lab, str)
            and len(lab) == 25
            and all("0" <= v < chr(48 + n) for v in lab),
            "invalid coloring",
        )
        word = line.split()[1]
        rows.append((word, parse(word), tuple(map(int, lab))))
    require(1 <= args.jobs <= 16, "thread count")
    evaluate(rows, proof, args.jobs)
    print(
        "From 11389 graphs, excluded",
        len(rows),
        "and left",
        len(left["high"]),
        "high plus",
        len(left["mixed"]),
        "mixed",
    )
    require(
        len(rows) == 7326 and len(left["high"]) == 774 and len(left["mixed"]) == 3289,
        "unexpected total",
    )
    if args.output:
        args.output.mkdir()
        for key, batch in left.items():
            (args.output / (key + ".txt")).write_text("".join(r + "\n" for r in batch))
    print("Global optimality remains open.")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument(
        "--residual", type=Path, help="directory produced by engine/first.sh"
    )
    ap.add_argument(
        "--output", type=Path, help="new directory for both surviving lists"
    )
    ap.add_argument("--jobs", type=int, default=1)
    check(ap.parse_args())
