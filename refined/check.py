"""Continue from the 25-map checkpoint with complete upper-cutoff exclusions."""

from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from enclosure.check import (
    CUTOFF,
    require,
    words,
    text_for,
    read_trees,
    tree_replay,
    check_table,
    residual,
)


def inputs():
    source = words()
    found = {}
    for line in (ROOT / "remaining/left.txt").read_text().splitlines():
        i, w = line.split()
        i = int(i)
        require(i in source and source[i][1] == w and i not in found, "word mismatch")
        found[i] = source[i]
    require(
        len(found) == 25
        and text_for(found) == (ROOT / "remaining/left.txt").read_text(),
        "checkpoint",
    )
    return found


def run(args):
    require(sys.byteorder == "little" and 1 <= args.jobs <= 128, "machine or jobs")
    first = inputs()
    removed = set()
    results = {}
    for p in sorted(HERE.glob("extra*.xz")):
        data = read_trees(p)
        require(
            data and data.keys() <= first.keys() and removed.isdisjoint(data),
            "extra or duplicate tree",
        )
        print(p.name, len(data), "maps", flush=True)
        if not args.tally:
            results.update(tree_replay(data, first, CUTOFF, args.jobs))
        removed.update(data)
    left = residual(first, removed)
    require(
        removed and text_for(left) == (HERE / "left.txt").read_text(), "residual list"
    )
    if args.tally:
        print("Coverage only. Numerical inequalities skipped.")
    else:
        require(results.keys() == removed, "incomplete comparison")
        check_table(HERE / "excluded.csv", results, first, False)
        print(
            "Trees",
            len(results),
            "leaves",
            sum(v[0] for v in results.values()),
            "lowest numerator",
            min(v[1] for v in results.values()),
            "denominator",
            1 << 42,
        )
    print("New exclusions", len(removed), "remaining maps", len(left))
    print("Continuous global comparison still open.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--tally", action="store_true")
    run(p.parse_args())
