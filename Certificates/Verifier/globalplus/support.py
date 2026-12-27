"""Exact support inequality from a directional polynomial on 25 points."""

import json
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import numpy as np
from flint import fmpz_poly as Poly
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from radial import U, LOW, positive, check, bern, add, mul, legendre, P
from fan.cover import certify


def matrix(rows, q, loss):
    n = len(q)
    for m in range(n + 1):
        Z = [[Q(0)] * (n + 1) for _ in range(n + 1)]
        T = [{} for _ in Z]
        for l in range(m, n + 1):
            if l < n:
                T[l][l + 1] = Q(l + 1 + m, 2 * l + 1)
            if l > m:
                T[l][l - 1] = Q(l - m, 2 * l + 1)
        for l in range(m, n + 1):
            h2 = Q(factorial(l + m), factorial(l - m) * (1 if m == 0 else 2))
            powers = [{l: Q(1)}]
            for _ in range(4):
                z = {}
                for a, c in powers[-1].items():
                    for b, d in T[a].items():
                        z[b] = z.get(b, 0) + c * d
                powers.append(z)
            for i, j, c in rows:
                if l >= len(c):
                    continue
                for a, f in powers[i].items():
                    for b, g in powers[j].items():
                        p = c[l] * f * g * h2 / 2
                        Z[a][b] += p
                        Z[b][a] += p
        if not m:
            base = Q(625, 2) * Z[0][0] - loss
            Z[0][0] = 2 * loss
            for l in range(1, n + 1):
                Z[0][l] = Z[l][0] = 25 * Z[0][l] - q[l - 1]
        positive([r[m:] for r in Z[m:]])
    return base


def polar(rows, q, z, d):
    t = [-1, 1 + d]
    field = legendre([0] + q, t)
    vals = [0] * 5
    for i, j, k in rows:
        vals[i + j] += sum(k)
    diag = [2 * z]
    v = [0]
    for x in reversed(vals):
        v = add(mul(t, v), [x])
    return certify(add(mul([2], field), mul([-1], add(diag, v))))


def numerators(rows, force, S, n):
    # r=4u/(1+u^2), sqrt(c)=(1-u^2)/(1+u^2).
    u = Poly([0, 1])
    L = 1 + u * u
    M = 1 - u * u
    deg = 2 * n + 1
    T = L * L - 8 * u * u
    Pk = [Poly([1]), T]
    for k in range(1, n):
        v = (2 * k + 1) * T * Pk[-1] - k * L**4 * Pk[-2]
        t = v // (k + 1)
        check(t * (k + 1) == v, "homogeneous Legendre recurrence")
        Pk.append(t)
    Z = [[Poly([]) for j in range(3)] for i in range(5)]

    def include(p, q, f):
        # f(u) x^p (1-x^2)^q y^q
        for z in range(q + 1):
            Z[p + 2 * z][q] += (-1) ** z * comb(q, z) * f

    include(0, 0, S * L**deg)
    for k, v in enumerate(force):
        for j in range(k + 1):
            h = j // 2
            i = k + 1 - 2 * h
            f = v * comb(k, j) * M**i * (2 * u) ** (2 * h) * L ** (deg - k - 1)
            if j % 2 == 0:
                include(i, h, f)
            else:
                include(i - 2, h + 1, -f)
    for i, j, c in rows:
        H = sum(
            (Pk[k] * L ** (deg - i - j - 1 - 2 * k) * v for k, v in enumerate(c)),
            Poly([]),
        )
        for z in range(0, i + j + 1, 2):
            h = sum(
                (-1) ** b * comb(j, b) * comb(i, z - b)
                for b in range(max(0, z - i), min(j, z) + 1)
            )
            p = i + j - z
            include(p, z // 2, -4 * u * H * h * M**p * (2 * u) ** z)
    return Z, 2 * deg


def transform(Z, n):
    lo = Q(1491, 10000)
    check(4 * lo / (1 + lo * lo) < LOW, "pair domain")

    def axis(N, a, b):
        A = []
        for i in range(N + 1):
            z = P([0])
            z.v = [Q(k == i) for k in range(N + 1)]
            A.append(bern(z, a, b))
        return np.array(A, dtype=object).T

    # Positive Bernstein weights induced by a fractional linear change.
    A = axis(n, lo, Q(1))
    for k in range(n + 1):
        A[k] *= 3**k * 4 ** (n - k)
    T = np.empty((n + 1, 5, 3), dtype=object)
    for i in range(5):
        for j in range(3):
            p = Z[i][j]
            check(p.degree() <= n, "pair degree")
            T[:, i, j] = [int(p[k]) for k in range(n + 1)]
    for j, M in enumerate([A, axis(4, Q(-1), Q(1)), axis(2, Q(0), Q(1))]):
        X = np.moveaxis(T, j, 0)
        Y = M @ X.reshape(len(X), -1)
        T = np.moveaxis(Y.reshape(X.shape), 0, j)
    large = max(abs(x) for x in T.ravel())
    v = T // max(1, (large // (1 << 58)) + 1)
    check(max(abs(x) for x in v.ravel()) <= 1 << 58, "integer range")
    return v.astype(np.int64)


def cover(a):
    def visit(a, depth=0):
        if a.min() >= 0:
            return 1
        check(depth < 100 and a.max() >= 0, ("unresolved", depth))
        # Choose the largest range of Bernstein coefficients over each axis.
        j = max(range(3), key=lambda j: (a.max(axis=j) - a.min(axis=j)).max())
        x = np.moveaxis(a, j, 0)
        left = np.empty_like(x)
        right = np.empty_like(x)
        for h in range(len(x)):
            left[h] = x[0]
            right[-1 - h] = x[-1]
            x = (x[1:] + x[:-1]) >> 1
        return visit(np.moveaxis(left, 0, j), depth + 1) + visit(
            np.moveaxis(right, 0, j), depth + 1
        )

    return visit(a)


def verify(data):
    q, rows, force, loss, z, S = (data[k] for k in ["q", "rows", "f", "loss", "z", "S"])
    d = Q(data["height"])
    n = len(q)
    check(n == 19 and len(force) == 4 and d == Q(".812") and S > 0, "layout")
    check(all(type(x) is int for x in [*q, *force, loss, z, S]), "scalar coefficients")
    for i, j, c in rows:
        check(all(type(x) is int for x in [i, j, *c]), "kernel integers")
        check(0 <= i <= j and i + j <= 4 and len(c) == n + 1 - j, "kernel")
    base = matrix(rows, q, loss)
    n1 = polar(rows, q, z, d)
    n2 = cover(transform(*numerators(rows, force, S, n)))
    return (base + 25 * z) / S - U, n1, n2


def main():
    data = json.loads((HERE / "support.json").read_text())
    margin, polar_count, pair_count = verify(data)
    check(margin > Q(".00057"), "support energy exclusion")
    d = Q(data["height"])
    check(1 - d * d < LOW * LOW and 2 * LOW < Q("1.168"), "support geometry")
    print("Polar Bernstein intervals", polar_count, "pair boxes", pair_count)
    print("Energy exclusion margin", margin)
    print("Support > .812, face circumradius < .5838, cofacial chords < 1.168")


if __name__ == "__main__":
    main()
