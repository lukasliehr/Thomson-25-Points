"""Reproduce the two-dimensional projected covers of four stationary neighborhoods."""

import argparse
import os
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from softplus.domain import CUTOFF, cover, symmetries
from softplus.entry import run as verify_entries
from softplus.entry import verify_outer
from softplus.proof import certify, inner, require
from softplus.signed import verify as signed_check


def compile_proof(work):
    lib = Path(work) / "gram.so"
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-march=native",
            "-fPIC",
            "-shared",
            "-fno-fast-math",
            "-ffp-contract=off",
            str(HERE / "gram.cpp"),
            "-o",
            str(lib),
        ],
        check=True,
        env={**os.environ, "TMPDIR": str(work)},
    )
    return lib


def certify_label(task):
    path, label, rows = task
    start = time.process_time()
    symmetries(label)
    base_count = inner(path, label) + verify_outer(path, label)
    data = []
    for row in rows:
        try:
            data.append((row, certify(path, label, row, False)))
        except Exception:
            print("Failure at", label, row, flush=True)
            raise
    counts, _, left = cover(label, data, 28)
    require(not left, f"Uncovered at {label}: {left}")
    return (
        label,
        len(rows) + base_count,
        sum(counts.values()),
        round(time.process_time() - start, 2),
    )


def run(jobs):
    print("Signed-tail intervals", signed_check(), flush=True)
    by_label = {l: [] for l in CUTOFF}
    for line in (HERE / "stations.txt").read_text().splitlines():
        l, *row = map(int, line.split())
        require(l in by_label and len(row) == 12)
        by_label[l].append(row)
    with TemporaryDirectory(dir=HERE) as name:
        lib = compile_proof(name)
        tasks = [(lib, l, v) for l, v in by_label.items()]
        with ProcessPoolExecutor(jobs) as pool:
            for label, n, k, t in pool.map(certify_label, tasks):
                print(
                    "Label",
                    label,
                    "Gram tests",
                    n,
                    "planar leaves",
                    k,
                    "CPU seconds",
                    t,
                    flush=True,
                )
    print("Verified radii in ten-thousandths", CUTOFF, flush=True)
    verify_entries()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    run(parser.parse_args().jobs)
