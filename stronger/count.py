"""Measure the table on plantri ASCII rows. Assumes the input is a valid sphere triangulation."""

import json
from itertools import combinations_with_replacement
from pathlib import Path
import sys

U = 2438127603000
labels = range(4, 9)
pairs = list(combinations_with_replacement(labels, 2))
triangles = [t for t in combinations_with_replacement(labels, 3) if t[:2] != (4, 4)]
data = json.loads(Path(__file__).with_name("psd.json").read_text())
D = dict(zip(labels, data["D"]))
C = dict(zip(pairs, data["C"]))
T = dict(zip(triangles, data["T"]))


def score(word):
    adj = [tuple(ord(c) - 97 for c in r) for r in word.split(",")]
    deg = [len(r) for r in adj]
    if len(adj) != 25:
        raise ValueError("Need 25 vertices")
    if min(deg) < 4 or max(deg) > 8 or deg.count(4) > 7:
        return None
    n = {j: deg.count(j) for j in labels}
    value = sum(n[d] * D[d] for d in labels)
    for (d, e), price in C.items():
        value += price * (n[d] * n[e] if d != e else n[d] * (n[d] - 1) // 2)
    nf = 0
    for i, neighbors in enumerate(adj):
        for j, k in zip(neighbors, neighbors[1:] + neighbors[:1]):
            if i < min(j, k):
                value += T[tuple(sorted((deg[i], deg[j], deg[k])))]
                nf += 1
    if nf != 46:
        raise ValueError("Need 46 faces")
    return value - U


def report(path):
    checked = excluded = 0
    with open(path) as f:
        for line in f:
            s = score(line.split()[1])
            if s is None:
                continue
            checked += 1
            if s >= 0:
                excluded += 1
    print(
        Path(path).name,
        "considered",
        checked,
        "excluded",
        excluded,
        "remaining",
        checked - excluded,
        flush=True,
    )


if __name__ == "__main__":
    for file in sys.argv[1:]:
        report(file)
