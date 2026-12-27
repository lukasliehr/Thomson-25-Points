"""Propagate the improved index bounds from a stationary point to a whole chart."""

from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from spectral.check import require


def check():
    # Crude common derivative bounds on a ball of diameter .009.
    r, d, k = Q(".009"), Q("1.000041"), Q(".978")
    require(
        d * d * (1 - r * r) > 1 and ((1 - k) * Q(".5838")) ** 2 > 2 * (r * d) ** 2,
        "row charts",
    )
    s2, s3, s4, s6, s8 = map(Q, ("19.59", "22.969", "31.113", "73.773", "202.121"))
    a, b, c = map(Q, ("42.16", "14.22", "24.53"))
    require(a * a > s4**2 + 4 * s8 and b * b > s8 and c * c > s3**2 + s6, "row sums")
    L = 6 * d**3 * (a + b) / k**4 + 6 * d**4 * c / k**3 + 3 * r * d**5 * s2 / k**2
    require(L < 530, "nearby Hessian")
    e = Q(".00451")
    require(r * d / 2 < e and (4 + e) ** 2 < 25 - Q("8.54"), "rotation frames")
    kappa = 1 + (e / (4 - e)) ** 2
    # Count, threshold at the critical point, radius, center test, uniform curvature.
    rows = [
        (25, "4.785", ".00450", "2.39", ".005"),
        (26, "2.588", ".00240", "1.30", ".028"),
        (27, "2.155", ".00200", "1.08", ".02"),
        (28, "1.690", ".00155", ".84", ".018"),
        (29, "1.189", ".00110", ".60", ".017"),
        (30, ".646", ".00060", ".32", ".002"),
        (31, ".056", ".00005", ".028", ".0015"),
    ]
    require(Q("19.14") / 4 == Q("4.785"), "Levi lower bound")
    for n, t, h, w, g in rows:
        t, h, w, g = map(Q, (t, h, w, g))
        require(
            2 * h <= r and t / kappa - 530 * h > w and w - 530 * h >= g > 0,
            "curvature transfer",
        )
        print(
            n,
            "positive directions. Variables",
            47 - n,
            "radius",
            h,
            "center threshold",
            w,
            "curvature",
            g,
        )


if __name__ == "__main__":
    check()
