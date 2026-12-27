"""Confirm the exceptional paths to reference 8400 and enumerate unsplit hulls."""

from collections import Counter
import csv
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "flips"))
from check import index, distances, require, words, transport, edge_set

sys.path.insert(0, str(ROOT))
from rigorous.hulls import classes


def check():
    data = words(HERE / "left.txt")
    prior = words(ROOT / "rigorous/left.txt")
    hubs = words(ROOT / "flips/hub.txt")
    catalog = words(ROOT / "graphs/fullerenes.txt")
    require(data.items() <= prior.items() <= hubs.items(), "checkpoint words")
    require(hubs[1911] == catalog[8400] and hubs[60] == catalog[430], "templates")
    T = index(hubs)
    lookup = distances(hubs, [1911], T)
    counts = Counter()
    hist = Counter()
    path_rows = []
    outside = set()
    for i, w in sorted(data.items()):
        degrees = list(map(len, w.split(",")))
        counts[degrees.count(4), degrees.count(7)] += 1
        require(i in lookup, "unconnected map")
        c, p, path = lookup[i]
        if len(path) > 2:
            outside.add(i)
        require(c == 1911 and len(path) <= 3, "path length")
        common = transport(p, edge_set(w)) & edge_set(hubs[c])
        require(len(common) >= 69 - len(path), "common edges")
        hist[len(path)] += 1
        code = "".join(chr(97 + k) for k in p)
        chain = ",".join(f"{u}-{v}>{j}" for (u, v), j in path) or "-"
        path_rows.append(f"{i} {c} {code} {chain}\n")
    require(outside == {57}, "exceptional word")
    require(counts == {(0, 0): 14, (0, 1): 7, (1, 0): 4}, "degree profiles")
    print("Profile counts (fours, sevens)", dict(sorted(counts.items())))
    print("Distances to 8400 on the stored paths", dict(sorted(hist.items())))
    print("All but high 57 have paths of at most two flips.")
    out = classes(data, independent=True)
    rows = list(csv.DictReader(StringIO(out)))
    four = [r for r in rows if int(r["quads"]) == 4]
    require(
        len(four) <= 3
        and all(int(r["fours"]) <= 1 and not int(r["adjacent"]) for r in four),
        "four quadrilaterals",
    )
    require(
        all(
            int(r["quads"]) == 1 or not (int(r["sevens"]) and int(r["fours"]))
            for r in rows
        ),
        "nonsimplicial profiles",
    )
    require(
        Counter(int(r["quads"]) for r in rows) == {1: 68, 2: 70, 3: 26, 4: 3},
        "hull counts",
    )
    require(
        all(int(r["fours"]) * int(r["sevens"]) == 0 for r in rows), "coexisting degrees"
    )
    two = [r for r in rows if int(r["fours"]) == 2]
    require(
        len(two) == 1 and two[0]["map"] == "2450" and two[0]["remove"] == "17-24 18-19",
        "unique two-four case",
    )
    print(
        "No four and seven coexist. The only possible hull with two fours has two adjacent quadrilaterals."
    )
    return "".join(path_rows), out


if __name__ == "__main__":
    paths, hulls = check()
    require(paths == (HERE / "paths.txt").read_text(), "path ledger")
    require(hulls == (HERE / "hulls.csv").read_text(), "hull ledger")
