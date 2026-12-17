"""Enumerate the ways to fit 69 measured lengths, without prescribing the hull labeling."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lens.corridor import (
    A,
    edges,
    height,
    words,
    edge_list,
    permutation,
    require,
    accepts,
)

from lens.check import HERE, Mat, case, replay, decode
from arcglobal.entry import price, points
import argparse, subprocess
from tempfile import TemporaryDirectory
import numpy as np


def embeddings(must, avoid, target):
    G = [set() for _ in range(25)]
    F = [set() for _ in G]
    T = [set() for _ in G]
    for g, st in [(G, must), (F, avoid), (T, target)]:
        for i, j in st:
            g[i].add(j)
            g[j].add(i)
    order = []
    R = set(range(25))
    while R:
        i = max(R, key=lambda k: (len(G[k] - R), len(G[k]), -k))
        R.remove(i)
        order.append(i)
    Z = [{k for k in range(25) if len(T[k]) >= len(G[i])} for i in range(25)]
    p = [None] * 25

    def search(j):
        if j == 25:
            yield tuple(p)
            return
        i = order[j]
        S = Z[i] - set(p)
        for k in G[i]:
            if p[k] is not None:
                S = S & T[p[k]]
        for k in F[i]:
            if p[k] is not None:
                S = S - T[p[k]]
        for k in sorted(S):
            p[i] = k
            yield from search(j + 1)
        p[i] = None

    return search(0)


# p maps the labels of the template to the labels of the given cyclic word.
def fingerprint(word, p):
    inv = [p.index(i) for i in range(25)]
    rot = []
    for i in p:
        row = word.split(",")[i]
        a = [inv[ord(x) - 97] for x in row]
        j = a.index(min(a))
        rot.append(tuple(a[j:] + a[:j]))
    rev = [(r[0],) + r[:0:-1] for r in rot]
    return tuple(min(rot, rev))


from lens.corridor import SEGMENT_WIDTH as WIDTH


def patterns():
    table = words()
    known = {}
    for i in (59, 60):
        q = permutation(i)
        p = tuple(q.index(j) for j in range(25))
        known[i] = fingerprint(table[i], p)
    intervals = {}
    for j in range(10):
        t = A(j).union(A(j + 1)) / 10
        E = tuple(
            e for k, e in enumerate(edges) if height(k, t) + A(WIDTH) / 1000 < A(".925")
        )
        G = tuple(
            e
            for k, e in enumerate(edges)
            if height(k, t) - A(WIDTH) / 1000 > A("1.168")
        )
        intervals.setdefault((E, G), []).append(j)
    variants = {}
    for (E, G), items in intervals.items():
        for i, w in table.items():
            for p in embeddings(E, G, edge_list(w)):
                q = fingerprint(w, p)
                if q == known.get(i):
                    continue
                if (i, q) not in variants:
                    variants[i, q] = [p, set()]
                variants[i, q][1].update(items)
    return [
        (i, p, min(L) * 10, (max(L) + 1) * 10)
        for (i, q), (p, L) in sorted(variants.items())
    ]


def bounds(i, p, a, b):
    # Return constraints for the actual edges and for any extra template chords.
    # A missing template edge has length above .925.
    w = words()[i]
    E = edge_list(w)
    other = sorted(
        (j, k) for j in range(25) for k in range(j + 1, 25) if (j, k) not in E
    )
    full = E + other
    B = [(580, 1175)] * 69
    non = []
    t = A(a).union(A(b)) / 100
    for k, (u, v) in enumerate(edges):
        e = full.index(tuple(sorted((p[u], p[v]))))
        x = 1000 * height(k, t)
        lo = int(float(x.lower())) - WIDTH
        hi = int(float(x.upper())) + WIDTH + 1
        require(x > lo + WIDTH and x < hi - WIDTH, "rounding")
        if e < 69:
            B[e] = (max(lo, 580), min(hi, 1175))
            if B[e][0] >= B[e][1]:
                return None
        else:
            lo = max(lo, 925)
            hi = min(hi, 2000)
            if hi <= 925:
                return None
            require(lo < hi, "nonedge interval")
            non.append((e, lo, hi))
    return B, non


def panels():
    order = patterns()
    require(len(order) == 10, "additional cyclic words")
    h, it = decode((HERE / "any.xz").read_bytes(), 9828)
    instances = {}
    limits = {}
    for r, (i, p, a, b) in enumerate(order):
        ends = list(map(int, h.readline().split()))
        require(
            sorted(p) == list(range(25)) and ends[0] == a and ends[-1] == b, "coverage"
        )
        for l, u in zip(ends, ends[1:]):
            require(l < u, "panel order")
            V = bounds(i, p, l, u)
            require(V is not None, "bounds")
            B, extra = V
            row = next(it)
            k, beta = map(int, row[:2])
            require(k in (0, 1, 2), "reference")
            label = (0, 1, "midpoint")[k]
            ref = points(label)[0].tolist()
            X = Mat([ref[p.index(j)] for j in range(25)])
            key = f"{r}_{l}_{u}"
            prefix = np.array([beta, 2] + [0] * 75, dtype="<i4")
            instances[key] = case(
                key, i, words()[i], np.concatenate([prefix, row[2:]]), B, X, extra=extra
            )
            limits[key] = price(label)[2]
    require(not h.read() and next(it, None) is None, "trailing data")
    return instances, limits


def compare(exe, jobs):
    from lens.corridor import lengths

    for t in (0, 1):
        require(accepts(lengths(t), segment=True), "reference test")
    C, limits = panels()
    scores = replay(C, exe, jobs)
    require(scores.keys() == limits.keys() and len(scores) == 21, "all panels")
    for k, (q, _) in scores.items():
        require(A(q.numerator) / q.denominator < limits[k], ("segment", k))
    print(
        "Any labeling. 10 additional placements and 21 panels verified at width .028."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    jobs = p.parse_args().jobs
    require(1 <= jobs <= 21 and sys.byteorder == "little", "machine")
    with TemporaryDirectory() as d:
        exe = Path(d) / "price"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-march=native",
                "-O3",
                "-DTEMPLATE_CHORDS",
                HERE / "price.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        compare(exe, jobs)
