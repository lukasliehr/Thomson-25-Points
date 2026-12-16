"""Directed reconstruction and energy pruning for a 44-dimensional box."""

from pathlib import Path
import sys
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from center.balls import setup, A, Mat, dot, require, magnitude, center
from kernel import pairs


def fixed_chart(box, steps=24):
    """Enclose all matching centered tuples in a parameter box. None means inconclusive."""
    require(len(box) == 44 and steps >= 0)
    P, T, R, B, D, Z, H = setup()
    linear = (Z * Mat([[x] for x in box])).entries()

    def tangent(b):
        return [v + y for v, y in zip(linear, (D * Mat([[x] for x in b])).entries())]

    def clamp(s):
        require(s.is_finite(), "nonfinite squared norm")
        return max(A(0), min((A(".561") ** 2).upper(), s.upper())).union(
            max(A(0), min((A(".561") ** 2).lower(), s.lower()))
        )

    def correction(b):
        t = tangent(b)
        v = [
            (1 - clamp(t[j] * t[j] + t[j + 1] * t[j + 1])).sqrt()
            for j in range(0, 50, 2)
        ]
        return [-dot(row, v) for row in zip(*P)]

    b = [A(0)] * 3
    for _ in range(steps):
        b = [z.mid() for z in correction(b)]
    # The trial b need not be close. The residual pays for its full error.
    err = magnitude([v - y for v, y in zip(correction(b), b)]) / A(".51")
    t = tangent([x + A(0, err.upper()) for x in b])
    Y = []
    for i, p in enumerate(P):
        a, b = t[2 * i : 2 * i + 2]
        r = 1 - a * a - b * b
        if not r > 0:
            return None
        Y.append(
            [r.sqrt() * x + a * y + b * z for x, y, z in zip(p, T[2 * i], T[2 * i + 1])]
        )
    return Y


def boost(Y, b):
    require(len(b) == 3)
    h = (1 + dot(b, b)).sqrt()
    X = []
    for y in Y:
        s = dot(b, y)
        if not h + s > 0:
            return None
        X.append([(x + (1 + s / (1 + h)) * w) / (h + s) for x, w in zip(y, b)])
    return X


def estimate(Y, b):
    """Return rigorous minimum energy lower bound, a boost radius and 300 chord enclosures."""
    X = boost(Y, b)
    if X is None:
        return None
    potential = [A(0)] * 25
    radii = {}
    for i, j in pairs:
        r2 = 2 - 2 * dot(X[i], X[j])
        if not r2 > 0:
            return None
        r = r2.sqrt()
        radii[i, j] = r
        potential[i] += 1 / r
        potential[j] += 1 / r
    g = [dot(c, potential) / 2 for c in zip(*X)]
    lower = (sum(potential) / 2 - magnitude(g) ** 2 / 375).lower()
    radius = (magnitude(g) * 2 / 375).upper()
    factor = (-radius).exp().lower().union(radius.exp().upper())
    return lower, radius, {e: r * factor for e, r in radii.items()}


def solve(box):
    """Use a numerical boost as an untrusted proposal and return estimate() for the entire box."""
    Y = fixed_chart(box)
    if Y is None:
        return None
    y = np.array(Y, float)
    b = np.zeros(3)
    for _ in range(12):
        h = np.sqrt(1 + b @ b)
        x = (y + (1 + (y @ b) / (1 + h))[:, None] * b) / (h + y @ b)[:, None]
        s = 2 - 2 * x @ x.T
        np.fill_diagonal(s, np.inf)
        if s.min() <= 0:
            return None
        b -= x.T @ ((s**-0.5).sum(axis=1)) / 420
        if not np.isfinite(b).all() or np.linalg.norm(b) > 0.1:
            return None
    return estimate(Y, [A(round(1e12 * c)) / 10**12 for c in b])


if __name__ == "__main__":
    from chartplus.box import accepts, MATCH

    for label in MATCH:
        z = center(label)[0]
        trial = solve([c + A(0, A("1e-6")) for c in z])
        require(trial is not None)
        lb, r, chords = trial
        dots = {e: 1 - x * x / 2 for e, x in chords.items()}
        perm = [ord(c) - 97 for c in MATCH[label]]
        require(accepts(dots, label, perm))
        print("Verified box in the reduced chart", label, "boost correction <", r)
