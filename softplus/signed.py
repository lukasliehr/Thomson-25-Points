"""Signed stereographic remainder bounds. All arithmetic here is exact."""

import itertools
from fractions import Fraction as F
from functools import lru_cache
from math import comb, lcm

SHELLS = [
    # upper r, upper norm, lower denominator, three coefficients
    (690, 587, 846, 30, 243, 588),
    (720, 559, 810, 34, 226, 538),
    (750, 533, 778, 33, 210, 494),
    (780, 509, 748, 30, 196, 457),
    (810, 487, 720, 33, 183, 427),
    (840, 466, 695, 41, 196, 404),
    (870, 446, 671, 51, 238, 402),
    (900, 428, 648, 62, 284, 408),
    (930, 411, 627, 75, 337, 420),
    (960, 395, 608, 87, 386, 440),
]


def need(x):
    if not x:
        raise ArithmeticError("signed remainder check")


class Poly(dict):
    def __init__(self, x):
        super().__init__(x if isinstance(x, dict) else {(0, 0): F(x)})

    def __add__(self, q):
        z = self.copy()
        for ij, a in Poly(q).items():
            z[ij] = z.get(ij, 0) + a
        return Poly(z)

    __radd__ = __add__

    def __neg__(self):
        return Poly({ij: -v for ij, v in self.items()})

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return (-self) + q

    def __mul__(self, q):
        z = {}
        for (i, j), v in self.items():
            for (k, l), w in Poly(q).items():
                h = (i + k, j + l)
                z[h] = z.get(h, 0) + v * w
        return Poly(z)

    __rmul__ = __mul__

    def __pow__(self, p):
        z = Poly(1)
        for _ in range(p):
            z = z * self
        return z

    def shift(self, n):
        need(all(i >= n for (i, j), v in self.items() if v))
        return Poly({(i - n, j): v for (i, j), v in self.items() if v})


def polynomials(A, B, D):
    x = Poly({(1, 0): F(1)})
    u = Poly({(0, 1): F(1)})
    R = 1 + x * u
    v = R**3
    a = F(1, 2) * (R**2 - 1 - x * x)
    b2 = x * x - a * a
    h = F(1, 10) * (11 * R**2 - 1 + x * x)
    T = (
        1
        - F(4, 5) * a
        + F(3, 10) * (3 * a * a - x * x)
        + F(1, 5) * (3 * x * x * a - 5 * a**3)
        + F(1, 40) * (3 * x**4 - 30 * x * x * a * a + 35 * a**4)
    )
    yield A * v - (T * v - h).shift(4)
    J = h - F(2, 5) * R**2
    j = F(3, 5) - F(2, 5) * a + F(1, 10) * (3 * a * a - x * x)
    gx = -1 + 2 * a + F(3, 2) * x * x - F(9, 2) * a * a - 6 * a * x * x + 10 * a**3
    gy = -1 + 3 * a + F(3, 2) * x * x - F(15, 2) * a * a
    rx = (1 + a + v * gx).shift(2)
    ry = (1 + v * gy).shift(2)
    q = B * v - (j * v - J).shift(2)
    yield q
    yield q * q - F(1, 25) * (rx * rx + b2 * ry * ry)
    gx = 1 + a + v * (-1 + 2 * a)
    gy = 1 - v
    for sign in [-1, 1]:
        q = (D - F(6, 5) * x * x) * v + F(sign, 2) * (h - F(4, 5) * R**2 - F(1, 5) * v)
        yield q
        yield q * q - F(1, 25) * (gx * gx + b2 * gy * gy)


def bernstein(P, X):
    # First substitute x=Xt, u=2s-1, and clear the denominators.
    q = {}
    for (i, j), a in P.items():
        if not a:
            continue
        for k in range(j + 1):
            q[i, k] = q.get((i, k), 0) + a * X**i * comb(j, k) * 2**k * (-1) ** (j - k)
    n, m = max(i for i, j in q), max(j for i, j in q)
    den = lcm(*(v.denominator * comb(n, i) * comb(m, j) for (i, j), v in q.items()))
    rows = [[0] * (m + 1) for _ in range(n + 1)]
    for (i, j), v in q.items():
        rows[i][j] = (den // (v.denominator * comb(n, i) * comb(m, j))) * v.numerator

    def convert(row):
        return [sum(row[j] * comb(i, j) for j in range(i + 1)) for i in range(len(row))]

    return [convert(row) for row in zip(*map(convert, rows))]


def split(rows):
    # The outer coordinate is split. Child coefficients are transposed.
    left, right = [], []
    for row in zip(*rows):
        p, q = [], []
        while row:
            p.append(row[0] << (len(row) - 1))
            q.append(row[-1] << (len(row) - 1))
            row = [u + v for u, v in itertools.pairwise(row)]
        left.append(p)
        right.append(q[::-1])
    return left, right


def count(rows, X, R, x0=F(0), x1=F(1), y0=F(0), y1=F(1), k=0):
    if min(map(min, rows)) > 0 or 1 + X * x0 * (2 * y1 - 1) < R:
        return 1
    need(k < 40)
    p, q = split(rows)
    if k % 2 == 0:
        t = (y0 + y1) / 2
        return count(p, X, R, x0, x1, y0, t, k + 1) + count(
            q, X, R, x0, x1, t, y1, k + 1
        )
    t = (x0 + x1) / 2
    return count(p, X, R, x0, t, y0, y1, k + 1) + count(q, X, R, t, x1, y0, y1, k + 1)


@lru_cache(maxsize=1)
def verify():
    N = 0
    Y = F(".011")
    for row in SHELLS:
        upper, X, R, A, B, D = [F(x, 1000) for x in row]
        need(R * upper <= F(".5838") and R > 0 and X > 0 and A > 0 and B > 0 and D > 0)
        t = 1 / (2 * (1 - 2 * Y))
        tail = (
            (1 / R + X / (5 * R * R)) * t
            + F(2, 5) * (3 * t + Y / (1 - 2 * Y) ** 2) / R
            + F(1, 5) * (F(1, 2) + Y * t) / (R * R)
            + F(2, 5)
            + F(4, 5) * X
            + Y / 5
        )
        need(tail < 5)
        for f in polynomials(A, B, D):
            N += count(bernstein(f, X), X, R)
    return N


if __name__ == "__main__":
    print("Signed tail verified", verify())
