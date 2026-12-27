"""Gram and one-affine-function entry tests for the four larger neighborhoods."""

import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from arcglobal.nearest import WINDOW, radius
from chartplus.box import matched
from chartplus.linear import center, midpoint
from softplus.entry import aligned
from softplus.proof import A, Mat, dot, eye, pairs, positive, require

LABELS = tuple(WINDOW)
FLOORS = {0: 8315, 1: 8315, 429: 8311, 6066: 8329, "midpoint": 8312, "mean": 8308}
LIMITS = {0: 11355, 1: 11356, 429: 10400, 6066: 10449, "midpoint": 10360, "mean": 7055}


def points(label):
    if label == "midpoint":
        M, D = midpoint()
        return M, (M - D, M + D), (0, 1)
    if label == "mean":
        coords = tuple(aligned(k) for k in LABELS)
        return sum(coords, Mat(25, 3)) / 4, coords, LABELS
    P = center(label)
    return P, (P,), (label,)


@lru_cache(maxsize=6)
def price(label=0):
    """Use native labels for single centers and common labels for midpoint and mean."""
    M, coords, keys = points(label)
    B = M.transpose() * M
    tr = sum(B[i, i] for i in range(3))
    var = 25 - tr
    floor = A(FLOORS[label]) / 1000
    positive(B - eye(3) * floor)
    m = sum(x * x for x in (B - eye(3) * (tr / 3)).entries()).abs_upper().sqrt()
    s = A(LIMITS[label]) / 100000
    err = max(var.abs_upper(), (var - s).abs_upper())
    den = (floor.sqrt() + (A(25) / 3 - A(".1934") - s).sqrt()) ** 2
    require(
        s + ((m + A(".274") + A(".817") * s) ** 2 + err**2 / 3) / den + var
        < sum(radius(k) ** 2 for k in keys) / len(keys)
    )
    J = eye(25) - M * B.inv() * M.transpose()
    if label in ("mean", "midpoint"):
        extra = A(".049" if label == "mean" else ".220")
        for X in coords:
            q = sum(a * a for a in (J * X).entries()).abs_upper().sqrt()
            require((q + extra) ** 2 < s)
    return A(22), [2 * J[i, j] for i, j in pairs], s


def affine_accepts(dots, label=0):
    """Require the stationary inertia bounds. Dots are Arb intervals."""
    a, b, c = price(label)
    return a + dot(b, [dots[e] for e in pairs]) <= c


def gram2(label):
    d2 = radius(label) ** 2
    B = center(label)
    mu = A(FLOORS[label]) / 1000
    positive(B.transpose() * B - eye(3) * mu)
    require(4 * d2 < 1 and mu > 8)
    return d2 * (mu - d2 / 2)


def gram_accepts(dots, weights):
    """Weights on four references in common labels, in order 0,1,429,6066."""
    require(
        len(weights) == 4
        and min(weights) >= 0
        and all(type(w) is int for w in weights)
        and sum(weights) > 0
    )
    w = [A(x) / sum(weights) for x in weights]
    raw = [matched(l) for l in LABELS]
    M = [dot(w, col) for col in zip(*raw)]
    bound = dot(
        w,
        [
            gram2(l) - sum((x - y) * (x - y) for x, y in zip(p, M))
            for l, p in zip(LABELS, raw)
        ],
    )
    return sum((dots[e] - y).abs_upper() ** 2 for e, y in zip(pairs, M)) <= bound


def tube(weights, rad, ambient=False, segment=False):
    keys = LABELS[:2] if segment else LABELS
    P = [aligned(k).entries() if ambient else matched(k) for k in keys]
    w = [A(v) / sum(weights) for v in weights]
    require(len(w) == len(keys))
    M = [dot(w, col) for col in zip(*P)]
    for p, l in zip(P, keys):
        R = radius(l) ** 2 if ambient else gram2(l)
        require(sum((x - y) * (x - y) for x, y in zip(p, M)) + A(rad) ** 2 < R, "tube")


def run():
    for key, value in LIMITS.items():
        price(key)
        print("Affine", key, value, "/ 100000")
    for label in LABELS:
        print("Gram", label, float(gram2(label).sqrt()))
    tube([0, 4092301, 4089831, 1817868], ".750")
    tube([1, 1], ".945", segment=True)
    tube([0, 40833, 40800, 18367], ".261", True)
    tube([1, 1], ".329", True, True)
    print("Gram tetrahedron .750, candidate segment .945")
    print("Ambient tetrahedron .261, candidate segment .329")
    center0 = matched(0)
    require(
        gram_accepts(
            {e: x + A(0, A(".05")) for e, x in zip(pairs, center0)}, [1, 0, 0, 0]
        )
    )


if __name__ == "__main__":
    run()
