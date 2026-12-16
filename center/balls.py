"""Stationary stopping balls in the 44 coordinates. Use after chartplus/check.py."""

from functools import lru_cache
from pathlib import Path
import numpy as np
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from center.check import frame, orthogonal, A, Mat, eye, dot, require
from chartplus.box import MATCH
from chartplus.check import BALL, centers
from kernel import numeric


def magnitude(v):
    return sum(a.abs_upper() ** 2 for a in v).sqrt().upper()


def aligned(label, P):
    perm = [ord(c) - 97 for c in MATCH[label]]
    require(sorted(perm) == list(range(25)))
    x = centers.read(label)[0]
    X = [x[perm.index(i)] for i in range(25)]
    if not label:
        return X
    # A proposal only. Orthogonalize two columns by verified Gram-Schmidt.
    U, _, V = np.linalg.svd(np.array(X, float).T @ np.array(P, float))
    R = U @ V
    a, b = [[A(round(float(x) * 10**12)) / 10**12 for x in col] for col in R.T[:2]]
    a = [x / dot(a, a).sqrt() for x in a]
    b = [y - x * dot(a, b) for x, y in zip(a, b)]
    b = [y / dot(b, b).sqrt() for y in b]
    c = [a[j - 2] * b[j - 1] - a[j - 1] * b[j - 2] for j in range(3)]
    if np.linalg.det(R) < 0:
        c = [-v for v in c]
    return (Mat(X) * Mat([a, b, c]).transpose()).tolist()


@lru_cache(maxsize=1)
def setup():
    P, T, R, B, D = frame()
    Z = orthogonal(R, B)
    H = R * (R.transpose() * R).inv() * R.transpose()
    return P, T, R, B, D, Z, H


@lru_cache(maxsize=4)
def center(label):
    P, T, R, B, D, Z, H = setup()
    C = aligned(label, P)
    require(all(dot(p, c) > 0 for p, c in zip(P, C)), "opposite chart")
    t = Mat([[dot(y, C[i // 2])] for i, y in enumerate(T)])
    m = max(magnitude([t[i, 0], t[i + 1, 0]]) for i in range(0, 50, 2))
    require(m < A(".561"))
    r = magnitude((H * t).entries())
    eps = magnitude([sum(x) for x in zip(*C)]) + magnitude((B * H * t).entries())
    return (Z.transpose() * t).entries(), m, r, eps


def test(label, radius):
    _, m, r, eps = center(label)
    top = A(".561")
    for _ in range(6):
        s = top / (1 - top**2).sqrt()
        a = A(".246") * A("2.9") * s
        b = A(".246") * eps
        require(a < 1)
        w = (a * b + (b * b + (1 - a * a) * (radius**2 + r**2)).sqrt()) / (1 - a * a)
        top = min(A(".561").upper(), (m + w).upper())
    return (w * (1 + s * s).sqrt() + A(".005005")).upper()


RADII = {0: 117, 1: 121, 429: 163, 6066: 174}
TUBES = {(0, 1): 62, (429, 6066): 96}


def verify():
    for label, k in RADII.items():
        w = test(label, A(k) / 1000)
        require(w < A(BALL[label]) / 1000, "stopping radius")
        print("44-dimensional ball", label, k, "/ 1000")
    for (i, j), k in TUBES.items():
        delta = [x - y for x, y in zip(center(i)[0], center(j)[0])]
        d = dot(delta, delta).sqrt()
        a, b = A(RADII[i]) / 1000, A(RADII[j]) / 1000
        s = (d * d + a * a - b * b) / (2 * d)
        r = A(k) / 1000
        require(
            0 < s < d and s * s + r * r < a * a and (d - s) ** 2 + r * r < b * b,
            "tube radius",
        )
        print("44-dimensional segment", i, j, k, "/ 1000")


def accepts(box):
    """Sufficient to finish an entire 44-coordinate box after these comparisons."""
    require(len(box) == 44)
    for label, k in RADII.items():
        delta = [x - y for x, y in zip(box, center(label)[0])]
        if magnitude(delta) < A(k) / 1000:
            return True
    for (i, j), k in TUBES.items():
        delta = [x - y for x, y in zip(box, center(i)[0])]
        direction = [x - y for x, y in zip(center(j)[0], center(i)[0])]
        t = dot(delta, direction) / dot(direction, direction)
        u = max(A(0), min(A(1), t.mid()))
        if magnitude([x - u * y for x, y in zip(delta, direction)]) < A(k) / 1000:
            return True
    return False


if __name__ == "__main__":
    verify()
    for label, k in RADII.items():
        require(accepts([x + A(0, A(k) / 7000) for x in center(label)[0]]))
