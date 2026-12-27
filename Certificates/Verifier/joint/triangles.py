"""Simplex Bernstein check of the universal three-point restriction."""
from energy import univariate, decode, polynomial
from flint import fmpq as Q, fmpq_mpoly_ctx
from geometry import need, m
from math import factorial, comb
from itertools import product


def simplex(P):
    deg = int(P.total_degree())
    coefs = []
    arr = [(tuple(map(int, idx)), v) for idx, v in P.terms()]
    for x, y, z in product(range(deg + 1), repeat=3):
        if x + y + z > deg:
            continue
        res = Q(0)
        for (a, b, c), u in arr:
            if a <= x and b <= y and c <= z:
                res += u * Q(
                    comb(x, a)
                    * comb(y, b)
                    * comb(z, c)
                    * factorial(a)
                    * factorial(b)
                    * factorial(c)
                    * factorial(deg - a - b - c),
                    factorial(deg),
                )
        coefs.append(res)
    return min(coefs)


def tri_poly(row):
    ctx = fmpq_mpoly_ctx.get(("x", "y", "z"))
    x, y, z = ctx.gens()
    lens = [[0, x, y], [x, 0, z], [y, z, 0]]
    T = [[1 - lens[i][j] * Q(1, 2) for j in range(3)] for i in range(3)]
    R0 = [[Q(17, 25)] * 3 for i in range(3)]
    return polynomial(row, [[1, 2], [0, 2], [0, 1]], T, R0)


def checktri(row, S, v):
    need(v * v >= 4 - m - (2 - (S - m) / 2) ** 2)
    need(m > 2 * max(abs(a) for a in decode(row)[3]) * v)
    univariate(row, [v] * 3)
    P = tri_poly(row)
    T = P.compose(*(m + (S - 3 * m) * x for x in P.context().gens()))
    return simplex(T)
