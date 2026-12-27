"""Recompute the two-template reduction from the certified residual words."""

from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "flips"))
from check import index, distances, edge_set, require, transport, words


def paths(left):
    source = words(ROOT / "enclosure/left.txt")
    hubs = words(ROOT / "flips/hub.txt")
    catalog = words(ROOT / "graphs/fullerenes.txt")
    centers = {60: 430, 1911: 8400}
    require(
        left and left.items() <= source.items() <= hubs.items(), "word disagreement"
    )
    for i, j in centers.items():
        require(hubs[i] == catalog[j], "incorrect template")
    # index checks cyclic orders under every isomorphism used in a transition.
    transitions = index(hubs)
    nearby = distances(hubs, centers, transitions)
    counts, degrees, paths = Counter(), Counter(), []
    for i, w in sorted(left.items()):
        d = list(map(len, w.split(",")))
        degrees[d.count(4), d.count(7)] += 1
        c, p, route = nearby[i]
        require(c in centers and len(route) <= 2, "path too long")
        require(sorted(p) == list(range(25)), "not a permutation")
        a = transport(p, edge_set(w))
        b = edge_set(hubs[c])
        require(len(a) == len(b) == 69 and len(a & b) >= 67, "too few common edges")
        changed = {v for e in a ^ b for v in e}
        require(len(changed) <= 8, "too many changed stars")
        counts[c, len(route)] += 1
        label = "".join(chr(97 + t) for t in p)
        steps = ",".join(f"{u}-{v}>{j}" for (u, v), j in route) or "-"
        paths.append(f"{i} {c} {label} {steps}\n")
    print("Map counts by (number of 4s, number of 7s)", dict(sorted(degrees.items())))
    print("Counts by (template ID, flips)", dict(sorted(counts.items())))
    print("At least 67 edges and 17 full neighbor sets agree.")
    return "".join(paths)


if __name__ == "__main__":
    result = paths(words(HERE / "left.txt"))
    require(result == (HERE / "paths.txt").read_text(), "incorrect path ledger")
