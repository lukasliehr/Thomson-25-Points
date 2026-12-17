"""Replay a single projection leaf and inspect its status in the published cover."""

import argparse
import json
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lens import gram
from lens.check import A, HERE, replay, require, words
from lens.filter import selection, test
from lens.union import load
from net.triangles import plans


def replay_one(key):
    i = int(key.split("_")[0])
    # Offsets follow the file order and lexical key order in lens/union.py.
    if i == 73:
        filename, ids, offset = "hard.xz", {73}, 761
    elif i in (59, 60):
        filename, ids, offset = "tighter.xz", {59, 60}, 761 + 5035
    else:
        filename, ids, offset = "union.xz", set(words()) - {59, 60, 73}, 0
    require(i in ids, "unknown map")
    path = HERE / filename
    domains = {}
    existing = gram.certificates()
    checked = {key: existing[key]} if key in existing else {}
    cases, limits = load(path, ids, domains, checked)
    require(key in cases, "leaf absent from this tree")
    nums = np.frombuffer(
        lzma.decompress((HERE / "bounds.xz").read_bytes()), dtype="<i8"
    )
    n = int(nums[offset + sorted(cases).index(key)])
    with TemporaryDirectory() as d:
        exe = Path(d) / "price"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                HERE / "price.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        q, m = replay({key: cases[key]}, exe, 1)[key]
    require(n == m, "numerator mismatch")
    row = domains[key]
    row.update(numerator=m, normalized_bound=str(q / limits[key]))
    print("Projection bound", q, "cutoff", limits[key])
    with lzma.open(HERE / "open.jsonl.xz", "rt") as src:
        published = [r for r in map(json.loads, src) if r["leaf"] == key]
    if checked:
        require(
            checked[key] > A(q.numerator) / q.denominator, "first harmonic inequality"
        )
        print("Closed by the first harmonic.")
    elif q <= limits[key]:
        print("Closed by the projection bound.")
    else:
        row["plans"] = [k for k, _ in selection(row)]
        require(published == [json.loads(json.dumps(row))], "export mismatch")
        print("Open in the published cover. Plan indices", row["plans"])
    if "plans" not in row:
        require(not published, "closed leaf in export")
    return row, cases[key], q, path, ids


def inspect_box(row, matching):
    plan_index, cuts = selection(row)[matching]
    plan = plans()[plan_index]
    box = [(580, 1175)] * 39
    for e, lo, hi in cuts:
        box[e] = (lo, hi)
    lengths = {pair: A(lo).union(A(hi)) / 1000 for pair, (lo, hi) in zip(plan[3], box)}
    print("Matching", matching, "plan", plan_index, "measured cuts", cuts)
    print("Result for this one intersection", test(row, plan_index, lengths))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaf", help="Tree key, for example 60_1010100011")
    parser.add_argument(
        "--matching",
        type=int,
        choices=range(8),
        help="Try one of the eight 39-length charts on an open leaf.",
    )
    parser.add_argument(
        "--fit",
        action="store_true",
        help="Try a fresh first-harmonic proposal and check it with outward arithmetic.",
    )
    parser.add_argument(
        "--steps",
        type=int,
        default=65,
        help="Initial iterations per smoothing stage with --fit.",
    )
    args = parser.parse_args()
    require(sys.byteorder == "little" and args.steps > 0, "machine or steps")
    row, record, q, path, ids = replay_one(args.leaf)
    if args.matching is not None:
        require("plans" in row, "choose an open leaf for --matching")
        inspect_box(row, args.matching)
    if args.fit:
        from lens.fit_gram import propose

        coeffs = propose(row, record, q, args.steps)
        trial = {args.leaf: coeffs}
        load(path, ids, constraints=trial)
        if trial[args.leaf] > A(q.numerator) / q.denominator:
            print("Checked first-harmonic certificate on this leaf")
            print(args.leaf, *coeffs)
        else:
            print("Inconclusive proposal. Published classification unchanged.")
    print("This checks one leaf, conditional on the mathematical prerequisites.")


if __name__ == "__main__":
    main()
