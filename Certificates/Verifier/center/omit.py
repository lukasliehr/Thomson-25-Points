"""Finite scalar checks for the 42-dimensional, one-deleted-point reduction."""

from fractions import Fraction as F
from itertools import product


def need(test, message):
    if not test:
        raise ArithmeticError(message)


def short_pair():
    small, large = F(".75"), F("1.175")
    for sides in product([small, large], repeat=3):
        x, y, z = [1 - r * r / 2 for r in sides]
        det = 1 - x * x - y * y - z * z + 2 * x * y * z
        need(det > 0 and min(x, y, z) > 0, "determinant")
        q = det / (1 + x + y + z) ** 2
        # atan(sqrt(q)) >= sqrt(q) (1-q/3)
        need(
            q < 1 and 4 * q * (1 - q / 3) ** 2 > (4 * F(22, 7) / 46) ** 2, "short side"
        )
    print("Every admissible triangulation has a chord shorter than .75.")


def exp_upper(t):
    return 1 + t + t * t / (2 * (1 - t / 3))


def cosh_upper(t):
    return 1 + t * t / (2 * (1 - t * t / 12))


def sinh_ratio(t):
    return 1 + t * t / (6 * (1 - t * t / 20))


def balance():
    t0 = F(".071")
    a = F("15.46")
    m = F(".017")
    z = 2 * t0
    need(a * (z - z**2 / 2 + z**3 / 6 - z**4 / 24) > 2 + 2 * m, "first boost bound")
    for t, bound, next_t in [
        (t0, F(10), F(".004")),
        (F(".004"), F("8.1"), F(".0025")),
        (F(".0025"), F("7.57"), None),
    ]:
        e, c, s = exp_upper(t), cosh_upper(t), sinh_ratio(t)
        need(e < F("1.08") and F(".75") * e < 1 and (1 + 1 / e) ** 2 > 2, "domains")
        V = F("20.6") * e
        k = 2 / (1 + e)
        A = (e + k) * V
        B = A - k * 144 / V
        need(0 < B < A, "anchor matrix")
        ratio2 = F(".75") ** 6 * (e * c) ** 3 * (A * B - 144 * k / e) * (c * s / 2) ** 2
        need(ratio2 < bound**2, "anchor response")
        if next_t:
            need(next_t * (a * (1 - t) - bound) > m, "centroid contraction")
        print("At half rapidity up to", t, "midpoint missing-chord ratio below", bound)
    need(V < F("20.66") and A * e * s / 2 < 24, "midpoint force term")
    need(F(".1") * e * e + 24 * t < F(".163"), "missing-point gradient")
    r0 = F(".58") / e
    D = F("7.57")
    chord = 2 * t * D
    need(chord < F(".04") and chord < r0, "endpoint ratio")
    loss = D * (V + F(".163") + chord**2 * V / (2 * r0**3))
    need(loss < F("158.3") and F("187.5") - loss > 29, "inverse bound")
    print(
        "At most one stationary completion for a fixed 24-point conformal class and short anchor."
    )
    print(
        "For admissible trials the relative rapidity is at most the sum of boost gradient norms divided by 29."
    )


if __name__ == "__main__":
    short_pair()
    balance()
