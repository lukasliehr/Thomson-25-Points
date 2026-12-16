"""Directed 42-parameter reconstruction using an anchor and a trial boost."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from center.recover import A, dot, magnitude, boost, require, pairs
from chartplus.check import centers
from chartplus.box import accepts


def minus(x, y):
    return [a - b for a, b in zip(x, y)]


def square(x):
    require(x.is_finite(), "non-finite interval")
    lo, hi = x.abs_lower(), x.abs_upper()
    return (lo * lo).lower().union((hi * hi).upper())


def force(a, others):
    s = [A(0) for _ in range(3)]
    for x in others:
        c = dot(a, x)
        r2 = 2 - 2 * c
        if not r2 > 0:
            return None
        r3 = r2 * r2.sqrt()
        s = [h + (z - c * y) / r3 for h, y, z in zip(s, a, x)]
    return s


def complete(retained, anchor, missing):
    """Given 24 retained unit rows, enforce exact force balance at the anchor."""
    require(set(retained) == set(range(25)) - {missing} and anchor in retained)
    a = retained[anchor]
    S = force(a, [x for i, x in retained.items() if i != anchor])
    if S is None:
        return None
    r2 = 2 / (A(1) / 4 + (A(1) / 16 + 4 * sum(square(v) for v in S)).sqrt())
    if not r2 > 0:
        return None
    p = [(1 - r2 / 2) * x - r2 * r2.sqrt() * v for x, v in zip(a, S)]
    return [p if i == missing else retained[i] for i in range(25)]


def enclose(retained, anchor, missing):
    """Enclose all compatible stationary completions. None is inconclusive."""
    X = complete(retained, anchor, missing)
    if X is None:
        return None
    if not magnitude([sum(t) for t in zip(*X)]) < A(".017"):
        return None
    # Positive pivots on the symmetric matrix 8.54 I - X^T X.
    M = [
        [A("8.54") * int(i == j) - dot(a, b) for j, b in enumerate(zip(*X))]
        for i, a in enumerate(zip(*X))
    ]
    for j in range(3):
        if not M[j][j] > 0:
            return None
        for r in range(j + 1, 3):
            for c in range(j + 1, 3):
                M[r][c] -= M[r][j] * M[j][c] / M[j][j]
    lengths = {}
    V = [A(0) for _ in range(25)]
    for i, j in pairs:
        r2 = 2 - 2 * dot(X[i], X[j])
        if not r2 > A(".58") ** 2:
            return None
        r = lengths[i, j] = r2.sqrt()
        V[i] += 1 / r
        V[j] += 1 / r
    if not lengths[tuple(sorted([anchor, missing]))] < A(".75"):
        return None
    if not all(v < A("20.6") for v in V):
        return None
    F = force(X[missing], retained.values())
    if F is None or not magnitude(F) < A(".1"):
        return None
    g = [dot(V, row) / 2 for row in zip(*X)]
    rho = (magnitude(g) / 29).upper()
    return rho, {
        e: r + A(0, ((10 if missing in e else 2) * rho).upper())
        for e, r in lengths.items()
    }


def stereo(X, T, a, b, c, missing):
    """Compute normalized coordinates using three retained points at 0,1,infinity."""
    require(len({a, b, c, missing}) == 4)
    h = X[c]
    u, v = T[2 * c : 2 * c + 2]

    def proj(x):
        d = 1 - dot(h, x)
        require(d > 0)
        return [dot(f, x) / d for f in (u, v)]

    s = proj(X[a])
    d = minus(proj(X[b]), s)
    q = dot(d, d)
    require(q > 0)
    z = {}
    for i, x in enumerate(X):
        if i not in (a, b, c, missing):
            w = minus(proj(x), s)
            z[i] = [dot(d, w) / q, (d[0] * w[1] - d[1] * w[0]) / q]
    return z, (s, d, h, u, v, {i: X[i] for i in (a, b, c)})


def representative(coords, chart, trial=None):
    """Use a fixed inverse stereographic map and an optional spatial boost."""
    s, d, h, u, v, anchors = chart
    Y = anchors.copy()
    require(len(coords) == 21 and not coords.keys() & anchors.keys())
    for i, (a, b) in coords.items():
        x = s[0] + a * d[0] - b * d[1]
        y = s[1] + a * d[1] + b * d[0]
        q = square(x) + square(y)
        Y[i] = [
            (2 * x * k + 2 * y * l + (q - 1) * m) / (1 + q) for k, l, m in zip(u, v, h)
        ]
    if trial is None:
        return Y
    row = boost(list(Y.values()), trial)
    return dict(zip(Y, row)) if row is not None else None


def example(label, radius):
    X, T, *_ = centers.read(label)
    i, j = min(pairs, key=lambda e: float(2 - 2 * dot(X[e[0]], X[e[1]])))
    c = min(
        (k for k in range(25) if k not in (i, j)), key=lambda k: float(dot(X[k], X[i]))
    )
    b = min(
        (k for k in range(25) if k not in (i, j, c)),
        key=lambda k: max(float(dot(X[k], X[i])), float(dot(X[k], X[c]))),
    )
    z, chart = stereo(X, T, i, b, c, j)
    delta = A(0, A(radius).upper())
    trial = {k: [a + delta, b + delta] for k, (a, b) in z.items()}
    bound = enclose(representative(trial, chart), i, j)
    if bound is None:
        return None
    rho, r = bound
    dots = {e: 1 - x * x / 2 for e, x in r.items()}
    if not accepts(dots, label):
        return None
    return i, j, b, c, rho


if __name__ == "__main__":
    for label in [0, 1, 429, 6066]:
        v = example(label, "3e-6")
        require(v is not None, "example not enclosed")
        print(
            "42 variables",
            label,
            "anchor, missing point, unit label, pole",
            v[:4],
            "correction",
            v[4],
        )
