"""Generate reusable rigorous fixed-point interpolation and Bernstein tables."""

import struct
import sys
import time
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import comb

from flint import arb as A
from flint import arb_poly as P
from flint import ctx

ctx.prec = 112
WIDE = "--wide" in sys.argv
Q = 1 << (25 if WIDE else 23)
NSEG = 72 if WIDE else 24
L = 13 if WIDE else 7
N = 61 if WIDE else 25


def up(x):
    y = int((x * Q).upper().ceil().unique_fmpz())
    if not -(1 << 31) < y < 1 << 31:
        raise ArithmeticError("overflow")
    return y


def rounded(x):
    y = up(x)
    if not A(y - 2) <= x * Q:
        raise ArithmeticError("wide coefficient")
    return y


def chords():
    if WIDE:
        return [580 + 10 * j for j in range(60)] + [1175]
    knots = [580 + 25 * j for j in range(25)]
    knots[17] = 1000
    knots[-1] = 1175
    return knots


X = chords()
x = [A(y) / 1000 for y in X]
R = A(607) / 1000


def bits(file, *values):
    file.write(struct.pack("<" + "i" * len(values), *values))


def polynomials():
    t = P([1, 0, -0.5])
    s = [P([1]), t]
    for k in range(1, L):
        s.append(((2 * k + 1) * t * s[k] - k * s[k - 1]) * (A(1) / (k + 1)))
    r = P([0, 1])
    full = [r * h for h in s[1:]] + [P([-1])]
    edge = [v * A(0.5) for v in full] + [r * (r - 0.75), r * (r - 0.75) * (r - 0.75)]
    return full, edge


def bernstein(p, m=2 * L + 1):
    coeff = p.coeffs()
    return [
        sum(
            (coeff[i] * comb(k, i) / comb(m, i) for i in range(min(k + 1, len(coeff)))),
            A(0),
        )
        for k in range(m + 1)
    ]


def ratio(p, d):
    return [u / v for u, v in zip(bernstein(p), bernstein(d))]


def save_prices(file):
    full, edge = polynomials()
    for lo in map(A, [".925", "1.2", "1.5", "1.75"]):
        for j in range(NSEG):
            w = (2 - lo) / NSEG
            d = P([lo + j * w, w])
            for row in zip(*(ratio(h(d), d) for h in full)):
                bits(file, *map(rounded, row))
    for value in x:
        bits(file, *(rounded(h(value) / value) for h in edge))
    for a, b in zip(x, x[1:]):
        d = P([a, b - a])
        rows = []
        for h in edge:
            y, z = h(a) / a, h(b) / b
            residual = h(d) - P([y, z - y]) * d
            rows.append(ratio(residual, d))
        for row in zip(*rows):
            bits(file, *map(rounded, row))


@lru_cache(None)
def axis(i):
    m = (x[i] + x[i + 1]) / 2
    a = x[i].union(x[i + 1])
    return a, m * m, a * a, (x[i + 1] - x[i]) ** 2 / 8


def positive(y):
    return max(0, up(y))


def hull(v):
    ax = [axis(i) for i in v]
    a, b, c = [r[1] for r in ax]
    U, V, W = [r[2] for r in ax]

    def det(f):
        p = 2 * (a * b + b * c + c * a) - a * a - b * b - c * c - f * a * b * c
        return (
            p
            + (U - a) * (2 * (V + W - U) - f * V * W)
            + (V - b) * (2 * (U + W - V) - f * U * W)
            + (W - c) * (2 * (U + V - W) - f * U * V)
        )

    if det(1 / (R * R)) < 0:
        return None
    D = det(1)
    if not D > 0:
        raise ArithmeticError(("need smaller grid", v, D))
    inv = 1 / D.sqrt()
    # Columns for -sum(s), each s_i, two hinges per side and the clipping constraint.
    out = [0] * 11
    for i in range(3):
        a, _, H, f = ax[i]
        B, C = [ax[(i + j) % 3][2] for j in [1, 2]]
        out[10] += positive(f * (12 * H + 2 * B * C / (R * R) - 4 * (B + C)))
        p = a * (B + C - H) / (4 - H)
        dp = (B + C - H) / (4 - H) + 2 * H * (B + C - 4) / (4 - H) ** 2
        k = a * (2 * (B + C - H) - B * C) / D
        out[0] += positive(A(1) * f * inv * (dp - k * p))
        for j, (u, du) in enumerate(
            [
                (p - 2 * a, dp - 2),
                ((H + B - C) / a, 1 - (B - C) / H),
                ((H + C - B) / a, 1 - (C - B) / H),
            ]
        ):
            z = (i + j) % 3
            pos = 1 + 3 * z
            dd = inv * (du - k * u)
            out[pos] += positive(-f * dd)
            for h, t in enumerate([830, 1000]):
                if X[v[z]] >= t:
                    val = 5 * (
                        (ax[z][0] - A(t) / 1000) * dd + (2 * inv * u if j == 0 else 0)
                    )
                    out[pos + 1 + h] += positive(-f * val)
    return out


@lru_cache(None)
def knot(v):
    angles = []
    for i in range(3):
        a, b, c = [x[v[(i + j) % 3]] for j in range(3)]
        angles.append(((b * b + c * c - a * a) / (b * c * (4 - a * a).sqrt())).asin())
    if any(not t.is_finite() for t in angles):
        raise ArithmeticError((v, angles, hull(tuple(min(j, N - 2) for j in v))))
    out = [up(-A(1) * sum(angles))]
    for i, y in enumerate(angles):
        n = X[v[i]]
        out.extend(
            [
                up(y),
                up(y * 5 * max(n - 830, 0) / 1000),
                up(y * 5 * max(n - 1000, 0) / 1000),
            ]
        )
    a, b, c = [x_i * x_i for x_i in [x[j] for j in v]]
    out.append(
        up(2 * (a * b + b * c + c * a) - a * a - b * b - c * c - a * b * c / (R * R))
    )
    return out


def save_angles(file):
    err = {}
    cells = set()
    for v in combinations_with_replacement(range(N - 1), 3):
        b = hull(v)
        if b is None:
            continue
        for perm in permutations(range(3)):
            c = [b[0]] + sum([b[1 + 3 * i : 4 + 3 * i] for i in perm], []) + [b[10]]
            cells.add(tuple(v[i] for i in perm))
            for w in product(*[[v[i], v[i] + 1] for i in perm]):
                if w not in err:
                    err[w] = c
                else:
                    err[w] = [max(u, z) for u, z in zip(err[w], c)]
    print(
        "angular rows",
        len(err),
        "max corrections ",
        [round(max(k[j] for k in err.values()) / Q, 6) for j in range(5)],
    )
    cap = {v: knot(v)[10] + e[10] for v, e in err.items()}
    keys = sorted(err, key=lambda v: (cap[v] < 0, v))
    idx = {v: i for i, v in enumerate(keys)}
    npos = sum(cap[v] >= 0 for v in keys)
    cross = set()
    for c in cells:
        vs = list(product(*[[j, j + 1] for j in c]))
        for p in vs:
            if cap[p] >= 0:
                for q in vs:
                    if cap[q] < 0:
                        den = cap[p] - cap[q]
                        weight = (1024 * cap[p] + den - 1) // den
                        cross.add((idx[p], idx[q], weight))
    print("positive", npos, "edges", len(cross))
    bits(file, len(keys))
    for v in keys:
        bits(file, *v, *[z + y for z, y in zip(knot(v)[:10], err[v])])
    bits(file, npos, len(cross))
    for row in sorted(cross):
        bits(file, *row)


def main(path):
    start = time.time()
    with open(path, "wb") as file:
        bits(file, Q, NSEG, N, rounded(A.pi() * 2))
        save_prices(file)
        save_angles(file)
    print("time", time.time() - start)


if __name__ == "__main__":
    main(("wide.bin" if WIDE else "table.bin"))
