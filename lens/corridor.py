"""One infinite tube in 69 chord lengths, simultaneously on all remaining maps."""

from pathlib import Path
from functools import lru_cache
import sys, lzma, argparse, subprocess
from tempfile import TemporaryDirectory
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lens.check import require, HERE, words, A, dot, case, replay
from arcglobal.entry import price, points
from chartplus.linear import center
from refined.geometry import read_cases
from kernel import edges, Mat

WIDTH = 36
SEGMENT_WIDTH = 28
DELTA = A(WIDTH) / 1000


def edge_list(word):
    return sorted(
        (i, ord(x) - 97)
        for i, r in enumerate(word.split(","))
        for x in r
        if ord(x) - 97 > i
    )


@lru_cache(maxsize=2)
def lengths(k):
    P = center(k).tolist()
    return [(2 - 2 * dot(P[i], P[j])).sqrt() for i, j in edges]


def height(k, t):
    a = lengths(0)[k]
    return a + (lengths(1)[k] - a) * t


def accepts(chords, *, segment=False):
    """Sufficient entry test on 69 Arb lengths in ID 60 order.

    The default requires the certified graph correspondence.
    With segment=True any one-to-one assignment of 25 labels suffices.
    A false result can also be due to interval overestimation.
    """
    require(len(chords) == 69, "template")
    d = [z - x for z, x in zip(chords, lengths(0))]
    v = [y - x for x, y in zip(lengths(0), lengths(1))]
    w = A(SEGMENT_WIDTH) / 1000 if segment else DELTA
    require(abs(v[16]) > 0, "direction")
    for j, dj in enumerate(d):
        if segment:
            if not (
                dj <= w + max(A(0), v[j].lower())
                and -dj <= w + max(A(0), -v[j].upper())
            ):
                return False
        for i in range(j):
            if not abs(v[i] * dj - v[j] * d[i]) <= w * (abs(v[i]) + abs(v[j])):
                return False
    return True


def permutation(i):
    frame = read_cases(False)[1]
    require(sorted(frame[i]) == sorted(frame[60]) == list(range(25)), "permutation")
    return [frame[60].index(j) for j in frame[i]]


def transfers(i):
    v = permutation(i)
    return [tuple(sorted((v[a], v[b]))) for a, b in edge_list(words()[i])]


def box(j, n, i):
    V = transfers(i)
    out = []
    for e in V:
        if e not in edges:
            out.append((580, 1175))
            continue
        t = A(j).union(A(j + 1)) / n
        x = 1000 * height(edges.index(e), t)
        l = int(float(x.lower())) - WIDTH
        u = int(float(x.upper())) + WIDTH + 1
        require(x > l + WIDTH and x < u - WIDTH, "enclosure")
        lo = max(580, l)
        hi = min(1175, u)
        require(lo < hi, "real edge")
        out.append((lo, hi))
    return out


def link(i, e):
    V = permutation(i)
    a, b = (V.index(u) for u in edges[e])
    row = words()[i].split(",")[a]
    k = row.index(chr(97 + b))
    return [
        [edges.index(tuple(sorted((V[j], V[ord(c) - 97])))) for j in (a, b)]
        for c in [row[k - 1], row[(k + 1) % len(row)]]
    ]


def rays():
    require(edges == edge_list(words()[60]), "template")
    # Both outgoing rays eventually violate an edge bound on every map.
    for i in words():
        shared = set(transfers(i))
        for e, sgn, t in [(66, -1, -250), (16, 1, 360)]:
            require(
                edges[e] in shared
                and sgn * (lengths(1)[e] - lengths(0)[e]) > 0
                and height(e, A(t) / 100) - DELTA > A("1.168"),
                "cofacial limit",
            )
        if i == 60:
            continue
        # A nonedge among these 69 chords has length strictly greater than .925.
        # On 59 only t>=1/2 is retained.
        hi = 50 if i == 59 else 360
        missing = [k for k, e in enumerate(edges) if e not in shared]
        for n in range(-250, hi):
            t = A(n).union(A(n + 1)) / 100
            require(
                any(height(e, t) + DELTA < A(".925") for e in missing),
                "forced short edge",
            )
    for e, l, u in [(66, -250, -100), (16, 200, 360)]:
        corners = link(60, e)
        if e == 16:
            require(
                sorted(map(sorted, link(59, e))) == sorted(map(sorted, corners)),
                "common hinge",
            )
        for n in range(l, u):
            t = A(n).union(A(n + 1)) / 100
            a = height(e, t) - DELTA
            require(a > 0, "diagonal")
            Z = A(0)
            for i, j in corners:
                b, c = height(i, t) + DELTA, height(j, t) + DELTA
                require(
                    b > 0
                    and c > 0
                    and a * a + A(".58") ** 2 > b * b
                    and a * a + A(".58") ** 2 > c * c,
                    "opposite monotonicity",
                )
                Z += (b * b + c * c - a * a) / (b * c)
            require(Z < 0, "outside ray")


def cases(i):
    intervals = (
        [(j, 6) for j in range(-6, 12)]
        if i == 60
        else [(j, 6) for j in range(3, 8)]
        + [(j, 12) for j in range(16, 20)]
        + [(j, 6) for j in (10, 11)]
    )
    f = "ray.xz" if i == 60 else "other.xz"
    y = np.frombuffer(lzma.decompress((HERE / f).read_bytes()), dtype=np.uint8).reshape(
        4, -1
    )
    a = np.ascontiguousarray(y.T).view("<u4").reshape(len(intervals), 9828)
    rows = ((a >> 1) ^ (np.uint32(0) - (a & 1))).view("<i4")
    result = {}
    limits = {}
    for (j, n), r in zip(intervals, rows):
        b, k = map(int, r[:2])
        require(k in (0, 1, 2), "label")
        label = [0, 1, "midpoint"][k]
        key = f"{i}_{j}_{n}"
        ref = points(label)[0].tolist()
        X = Mat([ref[u] for u in permutation(i)])
        limits[key] = price(label)[2]
        prefix = np.array([b, 6 if i == 60 else 1] + [0] * 75, dtype="<i4")
        result[key] = case(
            key, i, words()[i], np.concatenate([prefix, r[2:]]), box(j, n, i), X
        )
    return result, limits


def compare(exe, jobs):
    rays()
    require(accepts([height(j, A(3)) for j in range(69)]), "line entry")
    inst, limits = cases(60)
    b, d = cases(59)
    inst.update(b)
    limits.update(d)
    scores = replay(inst, exe, jobs)
    require(scores.keys() == limits.keys() and len(scores) == 29, "price records")
    for key, (v, _) in scores.items():
        require(A(v.numerator) / v.denominator < limits[key], ("corridor", key))
    print(
        "All 19 maps. Uniform chord width .036 about the whole affine line forces the candidate orbit."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=3)
    jobs = p.parse_args().jobs
    require(1 <= jobs <= 29 and sys.byteorder == "little", "machine")
    with TemporaryDirectory() as d:
        exe = Path(d) / "price"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-march=native",
                "-O3",
                HERE / "price.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        compare(exe, jobs)
