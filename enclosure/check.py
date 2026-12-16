"""Combine complete graph exclusions and a separate global energy floor."""

from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import io, sys, subprocess, argparse, csv
from fractions import Fraction

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from enclosure.codec import decode
from consistency.check import (
    words,
    read_bundle,
    residual,
    text_for,
    require,
    INTS,
    combined,
)

sys.path.insert(0, str(ROOT / "fast"))
from records import records, read
from verify import tables

CUTOFF = 2438127603
LOWER = 2437800000


def read_trees(file):
    payload = decode(read(file))
    s = io.BytesIO(payload)
    n = int(s.readline())

    def node(level):
        require(level <= 80, "tree depth")
        h = s.readline().split()
        if h[0] == b"L":
            require(len(h) == 2 and len(s.read(4 * INTS)) == 4 * INTS, "witness leaf")
        else:
            require(h[0] == b"S" and len(h) == 3, "split")
            node(level + 1)
            node(level + 1)

    trees = {}
    for _ in range(n):
        pos = s.tell()
        idx = int(s.readline())
        require(idx not in trees, "duplicate tree")
        node(0)
        trees[idx] = payload[pos : s.tell()]
    require(n > 0 and s.read() == b"", "incomplete trees")
    return trees


def tree_replay(rows, maps, threshold, jobs, on_verified=None):
    require(rows.keys() <= maps.keys(), "tree outside graph list")
    with TemporaryDirectory() as d:
        wd = Path(d)
        exe = wd / "trees"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                "-pthread",
                str(HERE / "parallel.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        ids = sorted(rows)
        src = wd / "words"
        src.write_text(text_for({i: maps[i] for i in ids}))
        path = wd / "data"
        path.write_bytes(combined([rows[i] for i in ids]))
        out = subprocess.check_output(
            [exe, src, path, str(threshold), str(jobs)], text=True
        )
        lines = [l.split() for l in out.splitlines()]
        require(
            lines[-1] == ["trees", str(len(ids)), "leaves", str(len(lines) - 1)],
            "wrong counts",
        )
        require(
            set(int(a[0].split("_")[0]) for a in lines[:-1]) == set(ids), "ID mismatch"
        )
        require(
            all(int(a[2]) * 10**7 > threshold * (1 << 42) for a in lines[:-1]),
            "bad leaf bound",
        )
        if on_verified is not None:
            on_verified(rows, lines[:-1])
        print(out, end="", flush=True)
        nums = {i: [] for i in rows}
        for entry in lines[:-1]:
            nums[int(entry[0].split("_")[0])].append(int(entry[2]))
        return {i: (len(v), min(v), 42) for i, v in nums.items()}


def grids(payload, maps, threshold, jobs, tally):
    rows = {}
    for i, w, blob in records(payload, True):
        require(i in maps and maps[i][1] == w, "word mismatch")
        rows[i] = blob
    require(set(rows) == maps.keys(), "missing matrix bounds")
    if tally or not rows:
        return {}
    with TemporaryDirectory() as d:
        wd = Path(d)
        exe = wd / "check"
        tab = tables(wd, True)
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-O3",
                "-march=native",
                str(HERE / "grid.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        m = min(jobs, len(rows))

        def one(k):
            ids = sorted(rows)[k::m]
            file = wd / f"part{k}"
            file.write_bytes(b"".join(rows[i] for i in ids))
            out = subprocess.check_output([exe, tab, file, str(threshold)], text=True)
            lines = [l.split() for l in out.splitlines()]
            require([int(i) for i, q in lines] == ids, "wrong certificate list")
            require(
                all(int(q) * 10**7 > threshold * (1 << 47) for i, q in lines),
                "insufficient bound",
            )
            return [(int(i), int(q)) for i, q in lines]

        with ThreadPoolExecutor(m) as pool:
            vals = sum(pool.map(one, range(m)), [])
        print(
            "Uniform-grid lower numerator",
            min(q for i, q in vals),
            "scale",
            2**47,
            "maps",
            len(vals),
            flush=True,
        )

        return {i: (1, q, 47) for i, q in vals}


def continuation(first):
    accepted = set()
    for path in sorted((ROOT / "consistency").glob("batch*.xz")):
        part = read_bundle(path, first)
        require(not accepted.intersection(part), "duplicate matrix proof")
        accepted.update(part)
    left = residual(first, accepted)
    require(
        text_for(left) == (ROOT / "consistency/left.txt").read_text(),
        "wrong preceding list",
    )
    extra = {}
    for line in (ROOT / "frontier/closed.txt").read_text().splitlines():
        idx, word = line.split()
        idx = int(idx)
        require(
            idx in first and first[idx] == ("high", word) and idx not in extra,
            "mismatch with degree-5/6 proof",
        )
        extra[idx] = word
    ft = read_trees(ROOT / "frontier/trees.xz")
    require(ft.keys() == extra.keys(), "frontier ID mismatch")
    return residual(left, extra)


def check_table(file, results, words, excluded):
    expected = {}
    with file.open() as stream:
        for row in csv.DictReader(stream):
            i = int(row["index"])
            require(
                i not in expected and words[i][0] == row["branch"],
                "wrong index or branch",
            )
            expected[i] = (
                int(row["leaves"]),
                int(row["lower_numerator"] if excluded else row["numerator"]),
                42 if excluded else int(row["binary_scale"]),
            )
    require(expected == results, "ledger does not match replay")


def check(args):
    require(
        sys.byteorder == "little" and args.jobs >= 1,
        "need little endian and positive count",
    )
    first = words()
    left = continuation(first)
    rare = read_trees(HERE / "closed.xz")
    require(rare.keys() <= left.keys(), "unexpected trees")
    require(1 <= args.jobs <= 128, "bad worker count")
    if not args.tally:
        verified = tree_replay(rare, left, CUTOFF, args.jobs)
        check_table(HERE / "excluded.csv", verified, first, True)
        print(
            "Additional upper-cutoff exclusions",
            len(verified),
            sum(x[0] for x in verified.values()),
            "leaves",
        )
    left = residual(left, rare)
    print("Remaining after upper-cutoff exclusions", len(left), flush=True)
    require(
        len(left) == 69 and text_for(left) == (HERE / "left.txt").read_text(),
        "wrong final residue",
    )
    if args.exclusions_only:
        print("Stopped at the 69-map list. Historical lower bound omitted.")
        return
    deep = read_trees(HERE / "difficult.xz")
    require(deep.keys() <= left.keys(), "incorrect lower-bound graph")
    verified = {}
    if not args.tally:
        verified = tree_replay(deep, left, LOWER, args.jobs)
    grid = grids(
        read(HERE / "grid.xz"), residual(left, deep), LOWER, args.jobs, args.tally
    )
    if args.tally:
        print("Union check only. Numerical bounds skipped.")
    else:
        verified.update(grid)
        require(verified.keys() == left.keys(), "uncovered graph")
        check_table(HERE / "lower.csv", verified, first, False)
        low = min(Fraction(n, 1 << shift) for k, n, shift in verified.values())
        require(
            low > Fraction(24378020327969, 10**11), "energy lower bound not reproduced"
        )
        print(
            "Global lower bound from residual maps",
            low,
            "> 243.78020327969",
            flush=True,
        )
    print("This leaves the question of global optimality open.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tally", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--exclusions-only", action="store_true", help="stop before the superseded lower-bound stage")
    check(ap.parse_args())
