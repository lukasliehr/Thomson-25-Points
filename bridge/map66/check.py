"""Verify the strict map 66 exclusion on the original length subdivision.

Default: replay every revised leaf. --changes replays just the changed
leaves. --inspect checks coverage and the ledger but skips integer replay.
"""

from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import contextlib
import io
import lzma
import subprocess
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from closing.check import inputs
from closing.search.search import WIDTH, encode
from lens import union
from lens.check import require

SOURCE = ROOT / "wide/local66.xz"
SLACK = 600 * Q("5.1e-10")


def revised(path):
    """Replace leaf parameters, keeping the whole header and subdivision."""
    header, rows = union.decode(SOURCE.read_bytes(), WIDTH)
    data = np.stack(list(rows))
    changes, patches = union.decode((HERE / "changes.xz").read_bytes(), WIDTH)
    old = {}
    for line in changes:
        pos, key, m = line.split()
        pos = int(pos)
        require(0 <= pos < len(data) and key not in old, "change index or name")
        updated = data[pos].astype(np.int64) + next(patches)
        require(updated.min() >= -(2**31) and updated.max() < 2**31, "row range")
        data[pos] = updated
        old[key] = (pos, int(m))
    require(len(old) == 29 and next(patches, None) is None, "change count")
    path.write_bytes(lzma.compress(header.read().encode("ascii") + b"\n" + encode(data), preset=0))
    return old


def gap(case, m):
    """Strictly positive means E > U, by nonnegativity of the projection."""
    return Q(m, 2**42) - union.U - SLACK * Q(case[1], 10**5)


def verify(args, work):
    require(inputs()[66][1] == union.words()[66], "map 66")
    updated = work / "local66.xz"
    old = revised(updated)
    cases, _ = union.load(updated, {66})
    keys = sorted(cases)
    require(len(keys) == 1454 and all(keys[pos] == k for k, (pos, _) in old.items()), "coverage")
    path = HERE / "bounds.xz"
    if not args.write:
        raw = lzma.decompress(path.read_bytes())
        ledger = dict(zip(keys, map(int, np.frombuffer(raw, dtype="<i8")), strict=True))
    todo = {k: cases[k] for k in old} if args.changes else cases
    if not args.inspect:
        exe = work / "price"
        subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", ROOT / "lens/price.cpp", "-o", exe], check=True)

        def replay(selected):
            print("Replaying", len(selected), "regions", flush=True)
            with contextlib.redirect_stdout(io.StringIO()):
                result = union.replay(selected, exe, min(len(selected), args.jobs))
            require(result.keys() == selected.keys(), "missing result")
            return {k: m for k, (_, m) in result.items()}

        computed = replay(todo)
        if args.write:
            ledger = computed
        else:
            require(computed == {k: ledger[k] for k in todo}, "numerator mismatch")
    if args.original:
        # Optional comparison only. The strict exclusion above does not use
        # any of the superseded bounds or any local ball theorem.
        before, limits = union.load(SOURCE, {66})
        require(before.keys() == cases.keys() and all(cases[k] == before[k] for k in keys if k not in old), "unchanged rows")
        previous = {k: m for k, (_, m) in old.items()}
        if not args.inspect:
            require(replay({k: before[k] for k in old}) == previous, "original numerator mismatch")
        q = {k: -gap(before[k], m) * Q(10**5, before[k][1]) for k, m in previous.items()}
        exceptions = [k for k in old if q[k] > limits[k]]
        require(min(q.values()) > 0 and len(exceptions) == 21, "original classification")
        print("Original exceptions", len(exceptions), *exceptions)

    margins = {k: gap(cases[k], m) for k, m in ledger.items()}
    worst = min(margins, key=margins.get)
    require(margins[worst] > 0, "strict bound")
    print("Ledger", len(ledger), "regions, smallest certified E - U at", worst, "is", margins[worst])
    if args.write:
        raw = np.array([ledger[k] for k in keys], dtype="<i8").tobytes()
        path.write_bytes(lzma.compress(raw))
    if args.inspect:
        print("Inspection only. No integer numerator was replayed.")
    elif args.changes:
        print("Only the 29 replacement numerators were replayed for the revised cover.")
    else:
        print("All revised numerators verified. Map 66 excluded by energy.")
    if args.emit:
        with args.emit.open("xb") as stream:
            stream.write(updated.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--changes", action="store_true", help="replay only the 29 replacements")
    mode.add_argument("--inspect", action="store_true", help="skip the integer calculations")
    mode.add_argument("--write", action="store_true", help="recompute the complete ledger and write bounds.xz")
    parser.add_argument("--original", action="store_true", help="also check the old inequalities at changed leaves")
    parser.add_argument("--emit", type=Path, help="write the complete revised cover to a new file")
    args = parser.parse_args()
    require(sys.byteorder == "little" and 1 <= args.jobs <= 64, "machine or job count")
    with TemporaryDirectory() as work:
        verify(args, Path(work))


if __name__ == "__main__":
    main()
