"""Centroid of any stationary N=25 tuple below the cutoff. Exact arithmetic."""

from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fan.cover import add, legendre, mul

A, B = 41312407035, 39849280502
G = [
    36730086792,
    27902676722,
    19927698272,
    13280842704,
    8042080163,
    4349651107,
    1914348709,
    643227047,
    64188651,
    212,
    14345397,
    99511312,
    71067589,
    58025255,
    9409892,
    3281926,
    66582,
]
H = [
    35384722765,
    26787137130,
    19047178260,
    12599343664,
    7561861400,
    4004131517,
    1710578575,
    510363345,
    17278685,
    -19311475,
    21344267,
    100507326,
    69856536,
    49389894,
    1631106,
    -1801121,
    0,
]
U = Q("243.8127603")


def require(ok):
    if not ok:
        raise ArithmeticError("centroid certificate")


def positive(poly):
    # Bernstein coefficients on [0,1] times n!, integral in this application.
    n = len(poly) - 1
    row = [
        sum(
            int(poly[j]) * comb(i, j) * (factorial(n) // comb(n, j))
            for j in range(i + 1)
        )
        for i in range(n + 1)
    ]
    require(all(int(v) == v for v in poly))

    def visit(b, depth):
        if min(b) > 0:
            return 1
        require(depth < 40)
        left, right = [], []
        while b:
            # At row length k the omitted divisor is 2**(n+1-k).
            left.append(b[0] << (len(b) - 1))
            right.append(b[-1] << (len(b) - 1))
            b = [v + w for v, w in zip(b, b[1:])]
        return visit(left, depth + 1) + visit(right[::-1], depth + 1)

    return visit(row, 0)


def verify():
    # r=2z. Then t=1-2 z^2.
    r = add([A], mul([0, -2], legendre(G, [1, 0, -2])))
    s = add([B], mul([0, -2], legendre(H, [1, 0, -2])))
    counts = positive(r), positive(add(mul(r, r), mul([-1, 0, 1], mul(s, s))))

    require(A > 0 and len(G) == len(H) and H[-1] == 0)
    pivot = Q(G[1])
    require(pivot > 0)
    for k in range(1, len(H) - 1):
        cross = (k + 1) * (Q(H[k], 2 * k + 1) + Q(H[k + 1], 2 * k + 3))
        pivot = G[k + 1] - cross**2 / (4 * pivot)
        require(pivot > 0)
    c = 25 * (H[0] + Q(H[1], 3)) - sum(H)
    d = 2 * A * U - 625 * G[0] + 25 * sum(G)
    require(c > 0 and d < c * Q(".01645"))
    print("Bernstein intervals", counts, "tridiagonal pivots", len(G) - 1)
    print("Sum norm <=", d / c, "< .01645, centroid norm < .000658")


if __name__ == "__main__":
    verify()
