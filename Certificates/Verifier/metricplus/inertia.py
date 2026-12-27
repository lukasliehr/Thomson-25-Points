"""Directional inertia bounds by the stationary force identities, without graphs."""

import json
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from metricplus.centroid import U, add, legendre, mul, positive, require


def block(g, h, k, d, m, start):
    # The tridiagonal matrix takes steps of two. Use only squared off-diagonals.
    pivot = Q(1)
    square = Q(0)
    count = 0
    for j in range(start, len(g), 2):
        a = (j + 1) ** 2 - m * m
        b = j * j - m * m
        t = 2 * j + 1
        diag = g[j] + h[j] * (Q(a, t * (t + 2)) + Q(b, t * (t - 2)))
        diag += k[j + 1] * Q(a, (t + 2) ** 2) + k[j - 1] * Q(b, (t - 2) ** 2)
        if j == 2 and m in (0, 2):
            diag -= d[m // 2]
        pivot = diag - square / pivot
        require(pivot > 0)
        if j + 2 < len(g):
            off = (
                Q(h[j], 2 * t * (t + 2))
                + Q(h[j + 2], 2 * (t + 4) * (t + 2))
                + Q(k[j + 1], (t + 2) ** 2)
            )
            square = a * ((j + 2) ** 2 - m * m) * off**2
        count += 1
    return count


def verify(data):
    a, b, g, h, k = (data[key] for key in ("a", "b", "g", "h", "k"))
    d = (data["d0"], data["d2"])
    n = len(g) - 1
    require(len(k) == n and len(h) == n - 1 and n >= 4 and a > 0 and min(d) > 0)
    require(all(type(x) is int for x in [a, b, *d, *g, *h, *k]))
    # r=2z. The normalized squared midpoint length is c=1-z^2.
    t = [1, 0, -2]
    c = [1, 0, -1]
    r = add([a], mul([0, -2], legendre(g, t)))
    p = legendre(h, t)
    q = legendre(k, t)
    first = add(mul([2], r), mul(c, add([b], mul([0, -4], add(p, q)))))
    second = add(
        add(mul([2], r), mul([-b], c)), mul([0, 0, 0, -4], add(p, mul([-1], q)))
    )
    boxes = tuple(map(positive, (r, first, second)))

    h = h + [0, 0]
    k = k + [0, 0]
    pivots = sum(
        block(g, h, k, d, m, start)
        for m in range(n + 1)
        for start in [max(m, 1), max(m, 1) + 1]
    )
    require(pivots == n * (n + 3) // 2)
    C = 25 * (h[0] + Q(h[2], 5) + Q(2 * k[1], 3)) - sum(h) - sum(k)
    B = (
        2 * a * U
        - 625 * (g[0] + Q(h[0], 3) + Q(k[1], 9))
        + 25 * (sum(g) + Q(sum(h) + sum(k), 3))
    )
    require(C != 0 and B > 0)
    print("Bernstein counts", boxes, "pivots", pivots, "quotient", B / C)
    return B, C, d


def main():
    low, high = map(verify, json.loads((HERE / "inertia.json").read_text()))
    require(low[1] < 0 < high[1])
    radius = Q(".274")
    a, b = Q(".18805"), Q(".1989")
    for (budget, scale, (u, v)), bound, cut in [
        (low, Q(".1934"), a),
        (high, Q(".202"), b),
    ]:
        c = abs(scale)
        require(c * bound + Q(9, 4) * u * bound**2 > budget)
        # Assuming F >= radius, c*x + (9/4)(u-v)*x^2 + (3/2)v*radius^2 <= budget.
        # The scalar expression increases for x between zero and bound.
        require(c + Q(9, 2) * (u - v) * bound > 0)
        require(c * cut + Q(9, 4) * (u - v) * cut**2 + Q(3, 2) * v * radius**2 > budget)
    require(a < 2 * b and b < 2 * a and a * a + b * b + (a - b) ** 2 < radius**2)
    print("All inertia eigenvalues minus 25/3 in (-.1934,.202), Frobenius error < .274")


if __name__ == "__main__":
    main()
