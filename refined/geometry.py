"""Linear and polynomial necessary conditions for all maps in the common frame."""

from pathlib import Path
from itertools import combinations
from functools import lru_cache
import sys, argparse

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from anchors.balls import A, centers, require, dot
from center.omitbox import square


def read_cases(compact):
    src = ROOT / "remaining" if compact else HERE
    cases = {
        int(i): w
        for i, w in map(str.split, (src / "left.txt").read_text().splitlines())
    }
    path = HERE / ("frame25.txt" if compact else "frame.txt")
    p = {
        int(i): [ord(k) - 97 for k in w]
        for i, w in map(str.split, path.read_text().splitlines())
    }
    require(p.keys() == cases.keys(), "frame")
    return cases, p


V = range(25)
PAIRS = list(combinations(V, 2))


@lru_cache(maxsize=2)
def systems(compact):
    cases, p = read_cases(compact)
    constraints = {}
    cut = (0, 5838, 9250, 12000, 15000, 17500)
    for i, w in cases.items():
        P = p[i]
        faces = set()
        d = [[0 if a == b else 25 for b in V] for a in V]
        for j, s in enumerate(w.split(",")):
            row = [P[ord(u) - 97] for u in s]
            for k, v in enumerate(row):
                d[P[j]][v] = 1
                faces.add(tuple(sorted((P[j], v, row[k - 1]))))
        require(len(faces) == 46, "triangles")
        for t in V:
            for a in V:
                for b in V:
                    d[a][b] = min(d[a][b], d[a][t] + d[t][b])
        bounds = {
            (a, b): (cut[min(5, d[a][b])], 11680 if d[a][b] == 1 else 20000)
            for a, b in PAIRS
        }
        constraints[i] = faces, bounds
    return constraints


def admissible(dots, compact=False):
    """Return all compatible word IDs for dots in the respective common ordering."""
    require(
        set(dots) == set(PAIRS) and all(x.is_finite() for x in dots.values()),
        "Gram data",
    )

    def t(i, j):
        return dots[min(i, j), max(i, j)]

    dist2 = {k: (2 - 2 * v) * 10**8 for k, v in dots.items()}

    @lru_cache(maxsize=None)
    def face(i, j, k):
        x, y, z = t(j, k), t(k, i), t(i, j)
        q = 1 + 2 * x * y * z - square(x) - square(y) - square(z)
        a = (1 - x) * (1 + x - y - z)
        b = (1 - y) * (1 + y - x - z)
        c = (1 - z) * (1 + z - x - y)
        if q <= 0 or 10**6 * q <= 812**2 * (a + b + c):
            return False
        for l in V:
            if l in (i, j, k):
                continue
            if a * t(i, l) + b * t(j, l) + c * t(k, l) > q:
                return False
        return True

    out = []
    for i, (tri, limits) in systems(compact).items():
        if any(
            dist2[k] <= lo * lo or (hi < 20000 and dist2[k] >= hi * hi)
            for k, (lo, hi) in limits.items()
        ):
            continue
        if all(face(*f) for f in tri):
            out.append(i)
    return out


def examples(compact):
    data, p = read_cases(compact)
    # Use only six variable edge products to force word 60.
    pins = [
        (4, 13),
        (7, 14),
        (8, 18),
        (15, 23),
        (21, 24),
        (10, 11) if compact else (0, 4),
    ]
    require(
        data[60]
        == dict(
            (int(i), w)
            for i, w in map(
                str.split, (ROOT / "graphs/fullerenes.txt").read_text().splitlines()
            )
        )[430],
        "candidate labels",
    )
    v = p[60]
    lower = 1 - A(".925") ** 2 / 2
    # The exact threshold comparison uses a direct edge-membership test.
    ids = [
        i
        for i, (tri, d) in systems(compact).items()
        if all(d[e][1] == 11680 for e in pins)
    ]
    require(ids == [60], "six forced edge choices")
    for label, margin in [(0, ".069"), (1, ".006")]:
        P, *_ = centers.read(label)
        X = [P[v.index(j)] for j in V]
        dots = {e: dot(X[e[0]], X[e[1]]) for e in PAIRS}
        require(all(dots[e] - A(margin) > lower for e in pins), "short pin margins")
        box = {
            e: y + A(0, A(margin)) if e in pins else A(0, 1) for e, y in dots.items()
        }
        require(admissible(box, compact) == [60], "reference band")
        print("Six products within", margin, "of reference", label, "force word 60.")
        # A coincident pair violates separation.
        impossible = box.copy()
        impossible[0, 2] = A(1)
        require(not admissible(impossible, compact), "infeasible Gram data")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compact", action="store_true")
    examples(p.parse_args().compact)
