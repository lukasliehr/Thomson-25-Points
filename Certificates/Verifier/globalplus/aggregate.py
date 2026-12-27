"""Simultaneous estimate of the single-charge Hessian anisotropies."""

import json
from math import factorial
from pathlib import Path
from fractions import Fraction as Q
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from radial import P, certify, L, t, r, c, check, U, derivative

LO = Q("10.68")
HI = Q("13.971")


def weight(k):
    return Q(2, (k - 1) * k * (k + 1) * (k + 2))


def weight4(k):
    return Q(2 * factorial(k - 4), factorial(k + 4))


def projection(k):
    w = weight(k)
    j = 1 - t**2

    def fun(order):
        if k < order:
            return P(0)
        return derivative(order, [0] * (k - order) + [1])

    a, b, d = map(fun, (2, 3, 4))
    return (
        w * (j * j * d - 4 * t * j * b + 2 * (1 + t * t) * a),
        4 * w * (j * b - t * a),
    )


def sums(data):
    g, h, q, d, p, p4, a, mu, z = (
        Q(data[key], data["scale"])
        if type(data[key]) == int
        else [Q(u, data["scale"]) for u in data[key]]
        for key in ["g", "h", "q", "d", "p", "p4", "a", "mu", "z"]
    )
    shift = Q(data["shift"])
    check(mu >= 0 and a >= 0 and min(g[1:]) >= 0 and min(h[1:]) >= 0, "energy weights")
    check(
        len(g) == len(q) + 2 == len(d) + 2 and len(h) == len(p) + 1 == len(p4) + 4,
        "dimensions",
    )
    check(
        all(
            v >= 0 and v * g[k] * weight(k) >= q[k - 2] ** 2 for k, v in enumerate(d, 2)
        ),
        "harmonic domination",
    )
    correction = Q(0)
    for h1, p1 in zip(h[1:], p):
        check(h1 or not p1, "vanishing weight")
        if h1:
            correction += p1**2 / (2 * h1)
    for l, p1 in enumerate(p4, 4):
        check(h[l] or not p1, "vanishing order four weight")
        if h[l]:
            correction += p1**2 / (2 * h[l] * weight4(l))
    count = certify(a - r * L(h))
    row_sum = sum(d) + a * U - 276 * h[0] + 12 * sum(h[1:]) + correction - 24 * z
    total = 2 * mu * U - 625 * g[0] + 25 * sum(g)
    x = r**5 * (mu - r * L(g))
    if shift:
        x = x - (1 + (1 + c) ** 2) - (LO + HI - 2 * shift) * (2 - c) * r**3
    count += certify(x)
    residual = Q(3, 2) * c - r**3 * (1 - t * t) * derivative(2, q)
    gap = r * residual * residual
    row = a + r * (L([0] + p) - z)
    direction = r * (1 - t * t) ** 2 * derivative(4, p4)
    pp = [projection(j) for j in range(2, len(g))]
    for b in range(2):
        price = sum((v * j[b] for v, j in zip(d, pp)), P(0))
        for sign in [-1, 1]:
            y = row + sign * r * price + (direction if b == 0 else -direction)
            count += certify(y)
            if b == 0 and sign == -1:
                count += certify(x * y - gap)
    return row_sum, total, count, shift


def verify():
    data = json.loads((HERE / "aggregate.json").read_text())
    row, total, count, shift = sums(data["mean"])
    check(
        shift == 0 and 0 < row < 1 and total > 0 and row * total < 25 * Q("15.48"),
        "mean square",
    )
    print("Mean squared half-difference < 15.48,", count, "Bernstein intervals")
    check(
        LO < Q("16.578") / 2 + Q("19.14") / 8 and HI > Q("27.941") / 2,
        "diagonal bounds",
    )
    for key, expected, lower, claims in [
        (
            "main",
            "20.5",
            "12371.47",
            [(26, "2.18"), (27, "1.75"), (28, "1.29"), (29, ".79"), (30, ".25")],
        ),
        (
            "second",
            "21",
            "12972.52",
            [(26, "2.22"), (27, "1.78"), (28, "1.309"), (29, ".797"), (30, ".244")],
        ),
    ]:
        row, total, count, z = sums(data[key])
        check(z == Q(expected) and 0 < row < Q(1, 2), "norm budget")
        check(50 * LO * HI - total > Q(lower), "trace")
        print(
            str(2 * z) + " tr(H) - tr(H^2) >", lower, ",", count, "Bernstein intervals"
        )
        for k, radius in claims:
            tau = Q(radius)
            check(
                0 < tau < z
                and (k - 1) * z * z + (48 - k) * (2 * z * tau - tau * tau) < Q(lower),
                "index",
            )
            print(k, "eigenvalues above", radius)


if __name__ == "__main__":
    verify()
