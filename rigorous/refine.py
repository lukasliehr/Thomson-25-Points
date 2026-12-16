"""Optional adaptive search for a stronger complete certificate on one map.

Only a complete output passing the independent integer verifier is exported.
"""

from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
from fractions import Fraction
import argparse
import io
import lzma
import subprocess
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from enclosure.codec import encode, LENGTH
from enclosure.check import CUTOFF, combined, read_trees, tree_replay, require, words


def start_tree(i, source):
    for p in source:
        rows = read_trees(p)
        if i in rows:
            return rows[i]
    raise ValueError(f"No source tree for {i}")


def unpack(i, record, old):
    names = []
    stream = io.BytesIO(record)
    require(int(stream.readline()) == i, "incorrect starting map")

    def visit(name):
        row = stream.readline()
        if row.startswith(b"S "):
            (old / (name + ".node")).write_bytes(row)
            visit(name + "0")
            visit(name + "1")
        else:
            require(row.startswith(b"L "), "bad leaf")
            mat = np.frombuffer(stream.read(LENGTH * 4), dtype="<i4")
            require(len(mat) == LENGTH, "short record")
            (mat / 2.0**26).tofile(old / (name + ".raw"))
            names.append(name)

    visit(str(i) + "_")
    require(not stream.read(), "extra input")
    return names


def pack(name, old, new, delta):
    node = name + ".node"
    p = old / node if (old / node).exists() else new / node
    row = p.read_bytes()
    if row.startswith(b"S "):
        return (
            row + pack(name + "0", old, new, delta) + pack(name + "1", old, new, delta)
        )
    require(row.startswith(b"L "), "unfinished proposal")
    v = np.fromfile(new / (name + ".raw"), dtype="<f8")
    require(len(v) == LENGTH and np.max(np.abs(v)) < 2, "unusable proposal")
    score = float(row.split()[1])
    tol = max(2, min(190, int((score + delta - 0.00145) * 7450)))
    return f"L {tol}\n".encode() + np.rint(v * 2**26).astype("<i4").tobytes()


def run(args):
    i = args.index
    data = words()
    source = dict(
        line.split() for line in (ROOT / "enclosure/left.txt").read_text().splitlines()
    )
    require(i in data and source[str(i)] == data[i][1], "source graph")
    t = Fraction(args.target) * 10**7
    require(
        0 < t <= CUTOFF and t.denominator == 1,
        "target must be on the 1e-7 grid and at most 243.8127603",
    )
    require(
        1 <= args.jobs <= 64 and 0 <= args.depth <= 40 and 0 < args.cap <= 100000,
        "work limits",
    )
    delta = float((CUTOFF - t) / 10**7)
    record = start_tree(
        i, [args.source] if args.source else sorted(HERE.glob("lower*.xz"))
    )
    with TemporaryDirectory() as d:
        wd = Path(d)
        old, new = wd / "old", wd / "new"
        old.mkdir()
        new.mkdir()
        names = unpack(i, record, old)
        print("Starting leaves", len(names), flush=True)
        exe = wd / "search"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-Ofast",
                "-march=native",
                str(HERE / "grow.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )

        def search(name):
            depth = min(args.depth, 40 - len(name.split("_")[1]))
            cmd = [
                exe,
                old,
                new,
                str(depth),
                "165",
                str(0.00233 - delta),
                str(args.cap),
                data[i][1],
                name,
            ]
            return subprocess.run(cmd).returncode

        with ThreadPoolExecutor(args.jobs) as pool:
            codes = list(pool.map(search, names))
        require(all(c == 0 for c in codes), "at least one subtree is incomplete")
        raw = combined([f"{i}\n".encode() + pack(str(i) + "_", old, new, delta)])
        proposed = wd / "proposal.xz"
        proposed.write_bytes(lzma.compress(encode(raw), preset=2))
        rows = read_trees(proposed)
        require(set(rows) == {i} and combined(list(rows.values())) == raw, "round trip")
        checked = tree_replay(rows, data, int(t), args.jobs)
        with args.output.open("xb") as f:
            f.write(proposed.read_bytes())
        count, minimum, k = checked[i]
        print("Verified", i, count, "leaves. Lower bound", Fraction(minimum, 1 << k))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int)
    parser.add_argument("target")
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--depth", type=int, default=19)
    parser.add_argument("--cap", type=int, default=95)
    run(parser.parse_args())
