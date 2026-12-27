"""Verify direct Cartesian lower bounds for the two outer radial intervals.

Run from the root with the usual verifier environment. Matrix checks and weak covers are separate.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile
import time

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bridge.cover.remainders import unrolled
from bridge.enlarge import gram, symmetry
from softplus.proof import A, require
from wide import chart, check


def source():
    """Use exactly the existing Taylor arithmetic, followed by the Cartesian domain test."""
    template = unrolled()
    return template[:template.index("struct Pair")] + (HERE / "cartesian.cpp").read_text()


def build(work):
    work = Path(work)
    src = work / "cartesian.cpp"
    src.write_text(source())
    subprocess.run(["g++", *check.FLAGS, str(src), "-o", str(work / "cartesian")], check=True)


def table(label):
    require(label in chart.LABELS)
    q = np.load(HERE / "tables" / f"direct{label}_610.npy", allow_pickle=False)
    require(q.shape == (300, 22) and q.dtype == np.float64 and np.isfinite(q).all())
    return q


def row(p, radius, separation, coefficients):
    r, b = separation
    rho2 = check.up((radius * A("1.00001") / 2)**2)
    least = check.down((A(".5838") / r)**2)
    data = [check.down(b), check.up(b), rho2, least, *coefficients]
    return " ".join([str(p), *(repr(float(x)) for x in data)]) + "\n"


def remainders(label, coefficients, work, pool):
    radius = chart.window(label)
    require(radius.contains(A(610 if label < 2 else 584) / 1000))
    pairs = chart.separations(label)
    require(len(pairs) == 300)
    inputs = [row(p, radius, pairs[p], coefficients[p]) for p in range(300)]

    def one(text):
        result = subprocess.run([str(Path(work) / "cartesian")], input=text, capture_output=True, text=True)
        require(result.returncode == 0, f"pair {label} {text.split()[0]}: {result.stdout} {result.stderr}")
        p, status, boxes, _depth = result.stdout.split()
        require(status == "VERIFIED" and p == text.split()[0])
        return int(boxes)

    return sum(pool.map(one, inputs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--label", type=int, action="append", choices=chart.LABELS)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--part", choices=["pairs", "symmetry", "both"], default="both")
    args = parser.parse_args()
    require(args.jobs > 0)
    gram.windows(610)
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(args.jobs) as pool:
        if args.part != "symmetry":
            build(work)
        for label in args.label or chart.LABELS:
            if args.part != "pairs":
                print("label", label, "verified action", symmetry.certify(label), flush=True)
            if args.part == "symmetry":
                continue
            start = time.monotonic()
            count = remainders(label, table(label), work, pool)
            print("label", label, "300 pair lower bounds,", count, "boxes,",
                  round(time.monotonic()-start, 1), "seconds", flush=True)
    print("No matrix or weak cover checks in this command.")


if __name__ == "__main__":
    main()
