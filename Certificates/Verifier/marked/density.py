"""Directed interval checks for the number of short hull edges."""

import json
from pathlib import Path
from functools import lru_cache
from itertools import combinations_with_replacement
from flint import fmpq as Q, fmpq_poly, arb, ctx
from check import U, require

ctx.prec = 80
lo, non, hi = Q(5838, 10000), Q(925, 1000), Q(1214, 1000)


def legendre(h):
    x = fmpq_poly([1, 0, Q(-1, 2)])
    a, b = fmpq_poly([1]), x
    y = fmpq_poly()
    for i, c in enumerate(h, 1):
        y += c * b
        a, b = b, ((2 * i + 1) * x * b - i * a) / (i + 1)
    return y


def positive(P, a, b, k=0):
    """Prove positivity by Taylor coefficients on dyadic subintervals."""
    X = P(fmpq_poly([(a + b) / 2, (b - a) / 2]))
    if X[0] > sum(abs(x) for x in X.coeffs()[1:]):
        return
    require(k < 40, "univariate check failed")
    positive(P, a, (a + b) / 2, k + 1)
    positive(P, (a + b) / 2, b, k + 1)


def verify(row):
    target = row["count"]
    require(type(target) is int, "count must be integral")
    D = Q(row["D"], 10000)
    knots = [Q(x, 10000) for x in row["knots"]]
    raw = [Q(x, 2**36) for x in row["v"]]
    cn, h, lam, wt, mu = raw[0], raw[1:14], raw[14], raw[15:-1], raw[-1]
    require(len(wt) == len(knots) and min(h + wt + [mu]) >= 0, "wrong weights")
    require(
        lo < knots[0] and knots[-1] == hi and all(x < y for x, y in zip(knots, knots[1:])), "knots"
    )
    require(lo < D < hi, "threshold")
    H = legendre(h)
    X = fmpq_poly([0, 1])
    cn -= Q(1, 100000)
    positive(mu - X * (H + cn), non, 2)
    # Choose the face constant to give the required count strictly.
    cf = (target - 1 + Q(1, 1000) + Q(25, 2) * sum(h) + mu * U - 231 * cn) / 46
    J = -mu - X * X * H.derivative()

    @lru_cache(None)
    def side(seg):
        """Range of the side, centered offset, energy and weight data."""
        a, b = seg
        mid, r = (a + b) / 2, (b - a) / 2
        y = arb(mid, r)
        g = arb((mu / mid - H(mid) + int(b <= D)) / 2)
        m = q = 0
        for i, (l, u) in enumerate(zip(knots, knots[1:])):
            if l <= mid <= u:
                m = (wt[i + 1] - wt[i]) / (u - l)
                q = wt[i] + m * (mid - l)
                break
        # Exact Taylor coefficients for the numerator of the derivative.
        T = J(fmpq_poly([mid, r]))
        gp = arb(T[0], sum(abs(c) for c in T.coeffs()[1:])) / (2 * y * y)
        return y, arb(mid), arb(0, r), g, gp, arb(q), arb(q, abs(m) * r), arb(m)

    def test(box, k):
        require(k < 90, "triangle check failed")
        # Ordered chord lengths and the circumradius condition can prune a box.
        if box[0][0] > box[1][1] or box[1][0] > box[2][1]:
            return 1
        x, m, dx, g, gp, p, P, pp = zip(*(side(s) for s in box))
        A, B, C = (v * v for v in x)
        F = 4 * A * B - (A + B - C) ** 2
        if F * arb(hi) ** 2 < 4 * A * B * C:
            return 1
        det = (F - A * B * C) / 4
        if det > 0:
            a, b, c = m
            d, e, f = (v * v for v in m)
            det0 = (4 * d * e - (d + e - f) ** 2 - d * e * f) / 4
            half_area = (det0.sqrt() / (4 - (d + e + f) / 2)).atan()
            z = sum(g) - cf - lam * (half_area - arb.pi() / 23)
            z -= (
                p[0] * (e + f - d) / (2 * b * c)
                + p[1] * (f + d - e) / (2 * c * a)
                + p[2] * (d + e - f) / (2 * a * b)
            )
            # Mean-value enclosure, using a derivative bound on the full box.
            budget = []
            ss = det.sqrt()
            for i, j, n in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
                a, b, c = x[i], x[j], x[n]
                d, e, f = a * a, b * b, c * c
                deriv = gp[i] - pp[i] * (e + f - d) / (2 * b * c) + P[i] * a / (b * c)
                deriv -= P[j] * (d + e - f) / (2 * d * c) + P[n] * (d + f - e) / (2 * d * b)
                deriv -= lam * a * (e + f - d) / (2 * (4 - d) * ss)
                budget.append(dx[i] * deriv)
            if z + sum(budget) > 0:
                return 1
            # The float conversion only selects a coordinate for subdivision.
            ix = max(range(3), key=lambda j: float(budget[j].rad()))
        else:
            ix = max(range(3), key=lambda j: box[j][1] - box[j][0])
        a, b = box[ix]
        mid = (a + b) / 2
        return sum(test(box[:ix] + (s,) + box[ix + 1 :], k + 1) for s in ((a, mid), (mid, b)))

    ends = sorted(set([lo, hi, D] + knots))
    total = 0
    for box in combinations_with_replacement(list(zip(ends, ends[1:])), 3):
        total += test(box, 0)
    print(f"At least {target} edges have chord < {D} ({total} terminal boxes)", flush=True)


if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("density.json").read_text())
    expected = [(9250, 56), (10000, 59), (10500, 63), (11000, 65), (11500, 67), (12000, 68)]
    require([(r["D"], r["count"]) for r in rows] == expected, "incomplete count table")
    for row in rows:
        verify(row)
