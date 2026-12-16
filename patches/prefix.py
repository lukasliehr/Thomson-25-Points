"""Numerical tests for a connected sequence of closed stars."""

import sys
from pathlib import Path
from search import run


def prefixes(word):
    adj = [[ord(v) - 97 for v in ns] for ns in word.split(",")]
    d = [len(ns) for ns in adj]
    closed = {}
    for _ in range(25):

        def score(i):
            ns = adj[i]
            overlap = sum(j in closed for j in ns)
            return (
                int(overlap > 0),
                1.1 * (d[i] - 5.5) ** 2
                + 1.5 * overlap
                + 0.18 * sum((d[j] - 5.5) ** 2 for j in ns),
                overlap,
                d[i],
                -i,
            )

        i = max((j for j in range(25) if j not in closed), key=score)
        closed[i] = adj[i]
        yield closed.copy()


def tests(path, ixs, ns):
    data = [line.split()[1] for line in open(path)]
    for i in ixs:
        for j, st in enumerate(prefixes(data[i]), 1):
            if j in ns:
                yield f"p{i}_{j}", st


if __name__ == "__main__":
    run(
        tests(sys.argv[1], list(map(int, sys.argv[2:])), [4, 6, 8, 10, 12]), "proposals"
    )
