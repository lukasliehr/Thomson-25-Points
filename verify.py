"""Run the completed components of the N=25 reduction. This is a partial CAP."""

import argparse
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CORE = [
    "local/check.py",
    "local/basin.py",
    "local/edges.py",
    "fan/cover.py",
    "marked/check.py",
    "globalplus/support.py",
    "marked/density.py",
    "valence/check.py",
    "fan/upper.py",
    "separators/check.py",
    "alternatives/verify.py",
    "alternatives/branch.py",
]
EXAMPLES = ["graphs/check.py", "census/verify.py", "patches/check.py"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--examples",
        action="store_true",
        help="Also check the stored graphs and patches",
    )
    parser.add_argument(
        "--research",
        action="store_true",
        help="Also verify path bounds and enlarged candidate and saddle regions",
    )
    args = parser.parse_args()
    more = (
        [
            "marked/edge_bound.py",
            "joint/check.py",
            "link/check.py",
            "contraction/align.py",
            "contraction/lift.py",
            "contraction/stationary.py",
            "contraction/box.py",
            "cells/aggregate.py",
        ]
        if args.research
        else []
    )
    start = time.monotonic()
    for path in CORE + more + (EXAMPLES if args.examples else []):
        print(f"\n--- {path} ---", flush=True)
        subprocess.run([sys.executable, "-B", path], cwd=ROOT, check=True)
    if args.research:
        subprocess.run(
            [sys.executable, "-B", "cells/check.py", "--slabs"], cwd=ROOT, check=True
        )
    print(f"\nSelected partial checks passed in {time.monotonic() - start:.1f} s.")
    print("These checks alone do not localize every possible global minimum.")


if __name__ == "__main__":
    main()
