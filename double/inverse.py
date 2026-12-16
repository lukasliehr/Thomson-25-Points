"""Rational scalar checks for two omitted charges. No numerical optimizer."""

from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from center.domain import bounds
from center.omit import exp_upper, cosh_upper, sinh_ratio, need

A = Q(".45")
B = Q(".315")
V = Q(20)
K = Q("26.5")
L = Q("1.15")
M = Q(".58")


def setup():
    need(Q(".77") + M**3 > 2 * A and 2 * M**3 + Q(".58") > 2 * A, "truncations")
    need(Q(".92") ** 3 > Q(".77"), "short chords")

    # h is the inverse sensitivity as a function of the SQUARED far length.
    def h(x):
        return (4 - x / 2) / x**2

    hmax = Q(1, 8) + (A - M**3) / B
    need(h(Q("1.8")) > hmax, "lower mean cross chord")
    need(h(Q("2.1")) > Q(".6"), "second band")
    need(Q(".59") ** 3 > A**2 and Q("2.1") - Q(".59") > L * L, "far opposite pair")
    a = A - B * (Q(".6") - Q(1, 8))
    need(Q(".45") ** 3 > a * a and Q("1.8") - Q(".45") > L * L, "near opposite pair")
    # Uniform moment and matrix hypotheses and height of boost at the endpoints.
    t = Q(".12")
    z = 2 * t
    need(
        (Q("14.46") * (z - z**3 / 3) - Q(".034")) ** 2 > 4 * (4 - L * L),
        "first rapidity",
    )
    need(
        (Q(".92") * exp_upper(t)) ** 2 < 2 and exp_upper(t) < Q("1.13"),
        "midpoint distances",
    )


def factors(T, opposed):
    e = exp_upper(T)
    c = cosh_upper(T)
    s = sinh_ratio(T)
    G = K + V * (e - 1)
    D = G * c * s / 2
    H = 2 * e * e - e
    if opposed:
        k = c**3
    else:
        z = e * c
        k = z * (1 + z) / 2
    need(k * H * A * A < B, "monotone response")
    need(k * A * H < 8, "positive determinant")
    return 2 * k * A * D / (1 - k * A * H / 8)


def bootstrap():
    for low, high in [(67, 120), (25, 67), (10, 25), (6, 10), (5, 6)]:
        T = Q(high, 1000)
        t = Q(low, 1000)
        N = Q("16.46") - Q("14.46") * (2 * T) ** 2 / 3 - 2 * T - Q(".034") / (2 * t)
        opposed = low == 67
        if opposed:
            need(N > 1 / t, "both drops positive")
        D = factors(T, opposed)
        need(D < N, "centroid contraction")
        print("Excluded half-rapidity band", low, high, "in thousandths")
    need(factors(Q(".005"), False) < Q("12.8"), "final chord ratio")


def response():
    t = Q(".005")
    e = exp_upper(t)
    s = t * sinh_ratio(t)
    h = e**2 * Q(".1") + e * s * (K + V * (e - 1)) / 2
    D = Q("12.8")
    d = 2 * t * D
    r = L / e
    need(d < M / e, "endpoint ratios")
    beta = (K + V * (2 * (e - 1) + (e + 1) * t)) / 2 + h + 3 * d
    cost = beta * D + D * d * d * (
        Q("31.2") * e**4 / 2 + 23 * e**3 / 4 + 1 / (2 * r**4) + 1 / (4 * r**3)
    )
    lower = Q("204.9")
    print("Gradient ratio (diagnostic)", float(cost), "curvature lower", float(lower))
    need(cost < Q("183.9") and lower - cost > 21, "inverse")
    print("Relative rapidity bounded by sum of endpoint gradient norms divided by 21.")


if __name__ == "__main__":
    setup()
    bootstrap()
    response()
    bounds(two=True)
