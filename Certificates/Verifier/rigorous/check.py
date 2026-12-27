"""Verify the continuation of the 69-map theorem with the existing tree checker."""

from fractions import Fraction
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from enclosure.check import (
    CUTOFF,
    words,
    require,
    read_trees,
    text_for,
    residual,
    tree_replay,
    check_table,
    continuation,
)

from rigorous.inertia import verify as check_inertia

FLOOR = 2437920000


def source():
    group = continuation(words())
    earlier = read_trees(ROOT / "enclosure/closed.xz")
    require(earlier.keys() <= group.keys(), "unexpected preceding tree")
    group = residual(group, earlier)
    require(
        len(group) == 69
        and text_for(group) == (ROOT / "enclosure/left.txt").read_text(),
        "incorrect input set",
    )
    return group


def stage(name, threshold, maps, args):
    found, actual = set(), {}
    for part in sorted(HERE.glob(name + "*.xz")):
        data = read_trees(part)
        require(data and data.keys() <= maps.keys(), "unexpected tree")
        require(not found.intersection(data), "repeated tree")
        found.update(data)
        print(part.name, "trees", len(data), flush=True)
        if not args.tally:
            hook = check_inertia if name == "lower" else None
            actual.update(tree_replay(data, maps, threshold, args.jobs, hook))
    require(found, "no trees")
    if not args.tally:
        require(found == actual.keys(), "incomplete replay")
        check_table(HERE / (name + ".csv"), actual, maps, False)
        print(name, "maps", len(found), "leaves", sum(t[0] for t in actual.values()))
    return found, actual


def check(args):
    require(
        sys.byteorder == "little" and 1 <= args.jobs <= 128, "machine or worker count"
    )
    inputs = source()
    removed, _ = stage("closed", CUTOFF, inputs, args)
    left = residual(inputs, removed)
    require(text_for(left) == (HERE / "left.txt").read_text(), "incorrect residue")
    print("New exclusions", len(removed), "remaining", len(left), flush=True)
    if args.exclusions_only:
        print("Stopped after the 37-map reduction. No global energy floor requested.")
        return
    covered, actual = stage("lower", FLOOR, left, args)
    require(covered == left.keys(), "missing lower bound")
    if args.tally:
        print("Only coverage and record structure checked. No energy conclusion.")
        return
    low = min(Fraction(n, 1 << k) for m, n, k in actual.values())
    require(low > Fraction(24379200068306, 10**11), "insufficient lower bound")
    print("Global lower bound from the remaining maps", low)
    print("Frobenius norm of the inertia error < .425")
    print("Global optimality remains open.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--tally", action="store_true")
    parser.add_argument("--exclusions-only", action="store_true")
    check(parser.parse_args())
