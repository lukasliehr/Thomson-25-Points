"""Check the exclusions found after the 19-map checkpoint and the list of remaining maps.

extraID.xz   complete cover with E > 243.8127603 on every region, in the format and with the verifier of enclosure/
localID.xz   complete cover on which every region has E > U or lies in a certified reference ball, in the format and with
             the verifier of lens/UNION.md
"""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from math import ceil
from multiprocessing import get_context
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import contextlib
import io
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from consistency.check import U as CUTOFF, require, residual, text_for, words


def fresh(task, *args):
    """Run in a new interpreter. The two verifiers load different modules under the name verify."""
    with ProcessPoolExecutor(1, mp_context=get_context("spawn")) as pool:
        return pool.submit(task, *args).result()


def inputs():
    """The 19 words of refined/left.txt with their branches"""
    source = words()
    text = (ROOT / "refined/left.txt").read_text()
    found = {}
    for line in text.splitlines():
        i, w = line.split()
        i = int(i)
        require(i in source and source[i][1] == w and i not in found, "word mismatch")
        found[i] = source[i]
    require(len(found) == 19 and text_for(found) == text, "checkpoint")
    return found


def files(kind, first, folder=HERE):
    found = {int(p.name[len(kind) : -3]): p for p in folder.glob(f"{kind}*.xz")}
    require(found.keys() <= first.keys(), "map")
    require(all(p.name == f"{kind}{i}.xz" for i, p in found.items()), "file name")
    return found


def exclusions(first, chosen, jobs):
    """Ledger rows of the strict covers. A map that is not chosen has only its coverage checked."""
    from enclosure.check import CUTOFF as threshold, read_trees, tree_replay

    require(threshold == CUTOFF, "energy cutoff")
    rows = {}
    for i, path in sorted(files("extra", first).items()):
        data = read_trees(path)
        require(data.keys() == {i}, "tree file")
        rows[i] = None
        if i in chosen:
            with contextlib.redirect_stdout(io.StringIO()):
                leaves, numerator, scale = tree_replay(data, first, CUTOFF, jobs)[i]
            rows[i] = f"{i},{first[i][0]},{leaves},{numerator},{scale}"
            print("excluded", rows[i], flush=True)
    return rows


def localisations(first, chosen, jobs, folder=HERE):
    """As above for the covers with reference balls. The last entry is the largest normalized squared projection bound,
    rounded up. A bound at most one enters the local theorem. A negative one contradicts E <= U."""
    from lens import union

    require(union.U == Q(CUTOFF, 10**7), "energy cutoff")
    rows = {}
    for i, path in sorted(files("local", first, folder).items()):
        cases, limits = union.load(path, {i})
        rows[i] = None
        if i in chosen:
            with TemporaryDirectory() as d:
                exe = Path(d) / "price"
                source = ROOT / "lens/price.cpp"
                subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", source, "-o", exe], check=True)
                with contextlib.redirect_stdout(io.StringIO()):
                    result = union.replay(cases, exe, jobs)
            require(result.keys() == cases.keys() == limits.keys(), "coverage")
            slack = 600 * Q("5.1e-10")
            worst = max(
                ((union.U - Q(m, 2**42)) * Q(10**5, cases[k][1]) + slack) / limits[k] for k, (_, m) in result.items()
            )
            require(worst <= 1, f"open region on map {i}")
            rows[i] = f"{i},{first[i][0]},{len(cases)},{ceil(worst * 10**4) / 10**4:.4f}"
            print("localised", rows[i], flush=True)
    return rows


def compare(name, header, rows, write):
    """Compare computed rows with a ledger, which must list exactly the maps that have a certificate"""
    path = HERE / name
    if write:
        path.write_text("\n".join([header] + [rows[i] for i in sorted(rows)]) + "\n")
        return
    stored = path.read_text().splitlines()
    require(stored[0] == header, name)
    ledger = {int(line.split(",")[0]): line for line in stored[1:]}
    require(list(ledger) == sorted(rows), f"maps in {name}")
    require(all(row in (None, ledger[i]) for i, row in rows.items()), f"entries of {name}")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--tally", action="store_true", help="check files, coverage and lists without the inequalities")
    p.add_argument("--map", type=int, action="append", help="verify the inequalities of this map only (repeatable)")
    p.add_argument("--write", action="store_true", help="write the ledgers and the list after a complete run")
    a = p.parse_args()
    require(sys.byteorder == "little" and 1 <= a.jobs <= 128, "machine or jobs")
    require(not (a.write and (a.tally or a.map)), "a complete run is needed for writing")
    first = inputs()
    chosen = set() if a.tally else set(a.map or first)
    strict = fresh(exclusions, first, chosen, a.jobs)
    local = fresh(localisations, first, chosen, a.jobs)
    require(strict.keys().isdisjoint(local), "two certificates for one map")
    done = strict.keys() | local.keys()
    require(set(a.map or ()) <= done, "no certificate for this map")
    compare("excluded.csv", "index,branch,leaves,numerator,binary_scale", strict, a.write)
    compare("localised.csv", "index,branch,regions,normalized_bound", local, a.write)
    left = residual(first, done)
    if a.write:
        (HERE / "left.txt").write_text(text_for(left))
    require((HERE / "left.txt").read_text() == text_for(left), "remaining list")
    skipped = sorted(done - chosen)
    if skipped:
        print("Inequalities not verified in this run for maps", *skipped)
    print("Closed maps", len(done), "remaining", len(left), *sorted(left))
    print("Global optimality", "is still open." if left else "follows.")


if __name__ == "__main__":
    main()
