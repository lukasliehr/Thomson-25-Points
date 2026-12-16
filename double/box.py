"""Directed two-charge reconstruction and stopping examples in 40 coordinates."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from center.omitbox import (
    A,
    force,
    square,
    stereo,
    minus,
    magnitude,
    require,
    pairs,
    centers,
    accepts,
)
from center.recover import boost
from kernel import Mat, eye
import numpy as np


def positive(mat):
    a = mat.tolist()
    for i in range(3):
        require(a[i][i] > 0, "positive pivot")
        for j in range(i + 1, 3):
            for k in range(i + 1, 3):
                a[j][k] -= a[i][k] * a[j][i] / a[i][i]


def norm(v):
    return sum(map(square, v)).sqrt()


def h(s):
    return (4 - s * s / 2) / s**4


def one(a, S):
    r2 = 2 / (A(1) / 4 + (A(1) / 16 + 4 * sum(square(v) for v in S)).sqrt())
    return [(1 - r2 / 2) * x - r2 * r2.sqrt() * v for x, v in zip(a, S)]


def enclose_missing(Y, labels, proposal, width):
    """Enclose the unique anchor-balanced pair near two exact unit proposals."""
    a, p, b, q = labels
    require(len(set(labels)) == 4 and set(Y) == set(range(25)) - {p, q}, "labels")
    radii = width if isinstance(width, (tuple, list)) else (width, width)
    require(len(radii) == 2 and all(r > 0 for r in radii), "proposal radii")
    trial = dict(Y)
    anchor = [a, b]
    for i, k in enumerate([p, q]):
        width = radii[i]
        otherwidth = radii[1 - i]
        center = proposal[i]
        other = proposal[1 - i]
        x = Y[anchor[i]]
        far = norm(minus(x, other)) - otherwidth
        if not far > 0:
            return None
        S = force(x, [Y[j] for j in Y if j != anchor[i]] + [other])
        if S is None:
            return None
        change = h(far)
        mag = norm(S) - change * otherwidth
        if not mag > 0:
            return None
        R = (2 / (A(1) / 4 + (A(1) / 16 + 4 * mag * mag).sqrt())).sqrt()
        if not R < 1:
            return None
        rate = R**3 * change
        error = magnitude(minus(center, one(x, S)))
        if not error + rate * otherwidth < width:
            return None
        trial[k] = [y + A(0, width.abs_upper()) for y in center]
    return [trial[i] for i in range(25)]


def guard(X, labels):
    """Check trial hypotheses and compute the rapidity error from the residual."""
    a, p, b, q = labels
    dots = Mat(X).transpose() * Mat(X)
    if not magnitude([sum(t) for t in zip(*X)]) < A(".017"):
        return None
    r = {}
    N = [Mat(3, 3) for _ in range(25)]
    for i, j in pairs:
        d = minus(X[i], X[j])
        s = norm(d)
        if not s > A(".58"):
            return None
        r[i, j] = r[j, i] = s
        c = Mat([[x] for x in d])
        H = c * c.transpose()
        M = H * (1 / s**3)
        N[i] += M
        N[j] += M
    if not r[p, q] > A("1.15"):
        return None
    stat = (
        r[a, p] ** 3 + r[b, q] ** 3 + A(".315") * (h(r[a, q]) + h(r[b, p]) - A(".25"))
    )
    if not stat < A(".90"):
        return None
    V = []
    try:
        positive(A("8.54") * eye(3) - dots)
        for i in range(25):
            inv = [1 / r[i, j] for j in range(25) if i != j]
            v = sum(inv)
            if not (
                v < A("20")
                and sum(x**3 for x in inv) < 23
                and sum(x**4 for x in inv) < A("31.2")
            ):
                return None
            V.append(v)
            y = Mat([[a] for a in X[i]])
            mat = (eye(3) - y * y.transpose()) * (v * eye(3) + N[i])
            positive(A("26.5") ** 2 * eye(3) - mat.transpose() * mat)
    except (ArithmeticError, np.linalg.LinAlgError, ValueError):
        return None
    for i in [p, q]:
        H = force(X[i], [X[j] for j in range(25) if j != i])
        if H is None or not magnitude(H) < A(".1"):
            return None
    G = [sum(v * x for v, x in zip(V, row)) / 2 for row in zip(*X)]
    rapid = (magnitude(G) / 21).upper()
    return rapid, {
        (i, j): r[i, j]
        + A(0, ((15 if i in (p, q) or j in (p, q) else 2) * rapid).upper())
        for i, j in pairs
    }


def representative(coords, chart, trial=None):
    s, d, u, v, w, anchors = chart
    Y = anchors.copy()
    require(len(coords) == 20 and not coords.keys() & anchors.keys(), "coordinates")
    for i, (a, b) in coords.items():
        x = s[0] + a * d[0] - b * d[1]
        y = s[1] + a * d[1] + b * d[0]
        q = square(x) + square(y)
        Y[i] = [
            (2 * x * k + 2 * y * l + (q - 1) * m) / (1 + q) for k, l, m in zip(v, w, u)
        ]
    if trial is None:
        return Y
    row = boost(list(Y.values()), trial)
    return dict(zip(Y, row)) if row is not None else None


LABELS = {
    0: (1, 6, 11, 19),
    1: (6, 15, 10, 11),
    429: (1, 6, 20, 21),
    6066: (2, 8, 13, 22),
}


def example(label, radius, width):
    X, T, *_ = centers.read(label)
    a, p, b, q = labels = LABELS[label]
    c = next(i for i in range(25) if i not in labels)
    z, chart = stereo(X, T, a, c, b, p)
    del z[q]
    delta = A(0, A(radius).upper())
    box = {k: [a + delta, b + delta] for k, (a, b) in z.items()}
    y = representative(box, chart)
    locked = enclose_missing(y, labels, [X[p], X[q]], A(width))
    if locked is None:
        return None
    bounds = guard(locked, labels)
    if bounds is None:
        return None
    rho, r = bounds
    dots = {e: 1 - x * x / 2 for e, x in r.items()}
    if not accepts(dots, label):
        return None
    return c, rho


if __name__ == "__main__":
    for label in LABELS:
        val = example(label, "3e-6", ".0006")
        require(val is not None, "40-coordinate example")
        print("Label", label, "unit label and correction", val)
