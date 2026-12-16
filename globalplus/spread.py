"""Half-trace variance and the three boost fields strengthen the Hessian index."""

import json
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from aggregate import L, r, c, certify, check, U, LO, HI


def variance(data):
    g, h, q, d, p, a, mu, z = (
        Q(data[key], data["scale"])
        if type(data[key]) == int
        else [Q(u, data["scale"]) for u in data[key]]
        for key in ["g", "h", "q", "d", "p", "a", "mu", "z"]
    )
    check(mu >= 0 and a >= 0 and min(g[1:]) >= 0 and min(h[1:]) >= 0, "energy weights")
    check(len(g) == len(q) + 1 == len(d) + 1 and len(h) == len(p) + 1, "dimensions")
    check(
        all(v >= 0 and v * g[k] >= q[k - 1] ** 2 for k, v in enumerate(d, 1)),
        "harmonic domination",
    )
    correction = Q(0)
    for h1, p1 in zip(h[1:], p):
        check(h1 or not p1, "vanishing weight")
        if h1:
            correction += p1**2 / (2 * h1)
    count = certify(a - r * L(h))
    row_sum = sum(d) + a * U - 276 * h[0] + 12 * sum(h[1:]) + correction - 24 * z
    total = 2 * mu * U - 625 * g[0] + 25 * sum(g)
    x = r**2 * (mu - r * L(g))
    count += certify(x)
    mean = (LO + HI) / 2
    residual = Q(1, 2) * (2 - c) - r**3 * (L([0] + q) + (mean + sum(q)) / 24)
    row = a + r * (L([0] + p) - z)
    price = L([0] + d)
    for sign in [-1, 1]:
        y = row + sign * r * price
        count += certify(y)
        if sign == -1:
            count += certify(r * r * x * y - residual * residual)
    return row_sum, total, count


def chord_sum():
    # r^2 - a r - b r^3 - c r^5 + d is a positive multiple of
    # (r-p)^2 (r-q)^2 (r+2p+2q).
    p, q = Q(".86"), Q("1.73")
    v = ((r - p) ** 2 * (r - q) ** 2 * (r + 2 * p + 2 * q)).v
    check(v[4] == 0 and v[2] > 0, "minorant")
    a, b, c, d = (-v[1] / v[2], -v[3] / v[2], -v[5] / v[2], v[0] / v[2])
    check(b > 0 and c < 0 and d > 0, "signs")
    x = 625 - Q(".01645") ** 2
    y = 2 * (625 + Q(625, 3) + Q(".274") ** 2)
    result = 300 * a + b * x + c * y - d * U
    check(result > Q("413.8"), "chord sum")
    return Q("413.8")


def verify():
    row, total, count = variance(json.loads((HERE / "spread.json").read_text()))
    limit = Q("22.63")
    check(0 < row < 1 and total > 0 and row * total < limit, "half-trace variance")
    print(
        "Sum of squared half-trace deviations below",
        float(limit),
        "in",
        count,
        "Bernstein intervals",
    )
    gain = 2 * (25 * ((HI - LO) / 2) ** 2 - limit)
    base = Q("12972.52") + gain
    lo, hi, cross = Q("24.103"), Q("26.472"), Q(".105")
    norm = Q("16.87")
    check(25 - Q(25, 3) + Q(".1934") < norm, "boost frame")
    M = 3 * U - chord_sum() / 4
    T = ((lo + hi) * M - 25 * lo * hi) / 2 + 25 * (Q(1, 2) + cross**2 / 4)
    z, b = Q(21), Q(2, 3)
    check(2 * b * z < (2 * b + b * b) * (lo + hi) / 2, "monotone boost correction")
    lower = base + (2 * b * z * M - (2 * b + b * b) * T) / norm
    check(lower > Q("13270.63"), "weighted trace")
    check(25 * (2 * max(hi - 25, 25 - lo) ** 2 + cross**2) / 4 < 28, "boost residual")
    print("Weighted trace above 13270.63")
    for k, j in [
        (25, 2990),
        (26, 2588),
        (27, 2155),
        (28, 1690),
        (29, 1189),
        (30, 646),
        (31, 56),
    ]:
        tau = Q(j, 1000)
        check(0 < tau < Q("12.5") < z, "threshold")
        error = 2 * b * z * tau * 28 / (norm * (Q("12.5") - tau) ** 2)
        upper = (k - 1) * z * z + (48 - k) * tau * (2 * z - tau) + error
        check(upper < Q("13270.63"), "index")
        print(k, "eigenvalues above", j, "/1000")


if __name__ == "__main__":
    verify()
