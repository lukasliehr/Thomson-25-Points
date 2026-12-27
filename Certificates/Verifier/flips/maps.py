"""Finite deductions from alternative triangulations of a nonsimplicial hull."""

from collections import Counter, defaultdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from stronger.filter import parse, require

sys.path.insert(0, str(ROOT / "fast"))
from match import key


def read(word):
    return [[ord(x) - 97 for x in l] for l in word.split(",")]


def write(ad):
    return ",".join("".join(chr(97 + i) for i in l) for l in ad)


def signature(ad):
    d = list(map(len, ad))
    return tuple(
        sorted((d[i], tuple(sorted(d[k] for k in q))) for i, q in enumerate(ad))
    )


def all_edges(ad):
    for i, link in enumerate(ad):
        for k, j in enumerate(link):
            if i < j:
                yield i, j, link[k - 1], link[(k + 1) % len(link)]


def insert(row, i, j, x):
    a, b = row.index(i), row.index(j)
    if (a + 1) % len(row) == b:
        row.insert(b, x)
    else:
        require((b + 1) % len(row) == a, "nonfacial triangle")
        row.insert(a, x)


def flip(G, e):
    i, j, u, v = e
    require(v not in G[u] and i in G[j], "missing or duplicate edge")
    H = [a.copy() for a in G]
    H[i].remove(j)
    H[j].remove(i)
    insert(H[u], i, j, v)
    insert(H[v], i, j, u)
    return H
