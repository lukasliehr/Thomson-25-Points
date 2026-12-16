"""Join all proof components. The fast tally mode assumes prior proof replays."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RUN = ROOT / "run"
sys.path.insert(0, str(ROOT / "fast"))
from records import records, read, require, load_words, size
from verify import tables, compile_cpp
from sift import rawtext, readparts, lookup, models
from enumerate import collect
from invariants import analyze
from cells.partition import parts


def py(script, *args, get=False):
    result = subprocess.run(
        [sys.executable, "-B", ROOT / script, *map(str, args)],
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE if get else None,
        check=True,
    )
    if get:
        print(result.stdout, end="", flush=True)
        return result.stdout


class MatrixCheck:
    def __init__(self, here, strict, jobs=1):
        require(jobs >= 1 and sys.byteorder == "little")
        self.jobs = jobs
        self.here = here
        self.resources = {}
        self.strict = strict

    def drop(self, words, filename, wide):
        if not filename.exists():
            raise FileNotFoundError(filename)
        data = read(filename)
        ids = []
        for i, w, _ in records(data, wide):
            require(i in words and words[i] == w)
            ids.append(i)
        if self.strict:
            if wide not in self.resources:
                path = self.here / ("wide" if wide else "medium")
                path.mkdir()
                tab = tables(path, wide)
                exe = path / "test"
                compile_cpp("check.cpp", exe, wide)
                self.resources[wide] = (tab, exe)
            tab, exe = self.resources[wide]
            width = size(wide)
            require(len(ids) > 0)
            n = min(len(ids), self.jobs)

            def process(k):
                begin, end = len(ids) * k // n, len(ids) * (k + 1) // n
                file = self.here / f"checking{k}.bin"
                file.write_bytes(data[width * begin : width * end])
                out = subprocess.run(
                    [exe, tab, file], text=True, stdout=subprocess.PIPE, check=True
                )
                rows = [line.split() for line in out.stdout.splitlines()]
                require([int(i) for i, b, ok, m in rows] == ids[begin:end])
                require(
                    all(
                        ok == "1"
                        and int(b) * 10**7 > 2438127603 * (1 << (47 if wide else 41))
                        for i, b, ok, m in rows
                    )
                )

            with ThreadPoolExecutor(n) as pool:
                list(pool.map(process, range(n)))
        for i in ids:
            del words[i]
        print(filename.name, len(ids), "excluded,", len(words), "left", flush=True)
        return len(ids)


def trees(bundle, words, matrix):
    ids = set(parts(read(bundle)))
    if matrix.strict:
        out = py(
            "cells/check.py",
            "--tree",
            bundle,
            "--words",
            words,
            "--jobs",
            matrix.jobs,
            get=True,
        )
        found = {int(r.split()[0]) for r in out.splitlines() if r and r[0].isdigit()}
        require(ids == found)
    return ids


def high(matrix, raw=None):
    if matrix.strict:
        args = [] if raw is None else ["--input", raw / "high.out"]
        py("fast/reduce.py", *args)
    else:
        py("fast/reduce.py", "--join-only")
    words = load_words(ROOT / "fast/residual.txt")
    matrix.drop(words, RUN / "high_wide.xz", True)
    require(rawtext(words.items()) == (RUN / "high257.txt").read_text())
    matrix.drop(words, RUN / "high_refined.xz", True)
    for i in sorted(trees(RUN / "high_extra.xz", ROOT / "fast/residual.txt", matrix)):
        require(i in words)
        del words[i]
    print("After adaptive whole-graph tests", len(words), flush=True)
    ids = trees(ROOT / "cells/trees.xz", ROOT / "graphs/fullerenes.txt", matrix)
    full = load_words(ROOT / "graphs/fullerenes.txt")
    # The nine new rows use exactly the same ordered word in both catalogs.
    for j in sorted(ids):
        (i,) = [k for k, w in words.items() if w == full[j]]
        del words[i]
    print("High-degree-minimum branch left", len(words), flush=True)
    return words


def snapshot(out):
    data = json.loads(read(RUN / "census.xz"))
    require(set(data) == {"high"} | {f"m{i:04}" for i in range(512)})
    for name, p in data.items():
        (out / (name + ".out")).write_text(p)
    require((out / "high.out").read_bytes() == read(ROOT / "fast/high.out.xz"))


def census(raw, check):
    logged = json.loads((RUN / "census.json").read_text())
    require(set(logged) == {"high"} | {f"m{i:04}" for i in range(512)})
    for name, row in logged.items():
        path = raw / (name + ".out")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"])
        if check:
            rec = collect(raw / (name + ".log"), path)
            require(
                all(
                    row[k] == rec[k]
                    for k in ["stages", "hist", "tables", "open", "sha256"]
                )
            )
        require(row["stages"][-1] == row["open"] + sum(map(sum, row["tables"])))
    print(
        "Census",
        sum(v["stages"][-1] for v in logged.values()),
        "scored,",
        sum(v["open"] for v in logged.values()),
        "left",
        flush=True,
    )


def mixed(matrix, raw, lo):
    p = RUN / f"mixed{lo:03}"
    rows = readparts(raw, lo, lo + 128)
    data = read(p.with_suffix(".colors.xz"))
    require(
        hashlib.sha256(rawtext(rows).encode()).digest() == data[:32]
        and len(data) == 32 + 6 * len(rows)
    )
    hist, after = lookup(
        [int.from_bytes(data[i : i + 6], "little") for i in range(32, len(data), 6)],
        models(),
        rows,
    )
    print(
        p.name,
        len(rows),
        "additional label counts",
        hist,
        "leaving",
        len(after),
        flush=True,
    )
    left = dict(after)
    for name in ["medium", "wide", "more"]:
        matrix.drop(left, p.with_suffix("." + name + ".xz"), name != "medium")
    return left


def adaptive(matrix, words, bundle):
    # Reconstruct the entire permitted word list before trusting any index.
    path = matrix.here / "permitted.txt"
    path.write_text(rawtext(words.items()))
    picked = trees(bundle, path, matrix)
    require(picked <= words.keys())
    print(bundle.name, len(picked), "checked", flush=True)
    return picked


def last_stage(matrix, original, exceptional):
    left = {}
    for lo in range(0, 512, 128):
        p = RUN / f"mixed{lo:03}"
        group = {i: w for i, w in original.items() if lo <= i // 100000 < lo + 128}
        matrix.drop(group, p.with_suffix(".polish.xz"), True)
        ids = adaptive(matrix, group, p.with_suffix(".extra.xz"))
        left.update((i, w) for i, w in group.items() if i not in ids)
    print(
        "Mixed before exceptional-case union",
        len(left),
        "new exclusions",
        len(exceptional & left.keys()),
    )
    return {i: w for i, w in left.items() if i not in exceptional}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--generated", type=Path, help="Fresh generator output for comparison"
    )
    ap.add_argument(
        "--tally",
        action="store_true",
        help="Assume numerical inequalities have already been replayed",
    )
    ap.add_argument("--only", choices=["high", "mixed", "all"], default="all")
    ap.add_argument(
        "--jobs", type=int, default=1, help="parallel workers for matrix witnesses"
    )
    ap.add_argument(
        "--make-list",
        action="store_true",
        help="Save the current residual words instead of comparing",
    )
    ap.add_argument(
        "--core-graphs",
        action="store_true",
        help="Stop at the structural theorem on 1,353 graphs",
    )
    args = ap.parse_args()
    strict = not args.tally
    with tempfile.TemporaryDirectory() as where:
        work = Path(where)
        matrix = MatrixCheck(work, strict, args.jobs)
        raw = args.generated
        if args.only != "high":
            if raw is None:
                raw = work / "words"
                raw.mkdir()
                snapshot(raw)
            census(raw, args.generated is not None)
        if args.only != "mixed":
            H = high(matrix, args.generated)
            if args.make_list:
                (RUN / "high_left.txt").write_text(rawtext(H.items()))
            else:
                require(rawtext(H.items()) == (RUN / "high_left.txt").read_text())
        if args.only != "high":
            if args.only == "mixed" and strict:
                py("stronger/verify.py")
            if strict and not args.generated:
                py("bulk/verify.py")
            M = {}
            for lo in range(0, 512, 128):
                left = mixed(matrix, raw, lo)
                require(not set(left) & set(M))
                M.update(left)
            require(len(M) == 1151)
            exceptional = adaptive(matrix, M, RUN / "exceptional.xz")
            require(exceptional == {12900876, 18900045, 46600428, 46600643})
            core = {i: w for i, w in M.items() if i not in exceptional}
            if args.only == "all":
                analyze(H, core, core=True)
            if args.core_graphs:
                M = core
            else:
                M = last_stage(matrix, M, exceptional)
                if args.only == "all":
                    analyze(H, M)
                if args.make_list:
                    (RUN / "mixed_left.txt").write_text(rawtext(M.items()))
                else:
                    require(rawtext(M.items()) == (RUN / "mixed_left.txt").read_text())
        if args.only == "all":
            print("Open rows", len(H), "+", len(M), "=", len(H) + len(M))
    if args.tally:
        print("Tally only. Continuous numerical checks were not run.")
    elif not args.generated:
        print("Replay from stored rows. Enumeration was not regenerated.")
    print("Open cases remain. This is not a global proof.")


if __name__ == "__main__":
    main()
