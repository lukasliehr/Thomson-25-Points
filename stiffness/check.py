"""Small rational bounds for local reduction to at most 22 search variables."""

from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from spectral.check import hermite, legendre, solve, require, BUDGET


def majorant(p, b):
    # Value at both ends, value and derivative at three interior points.
    rows = []
    for r in map(F, ["1.17", "1.63", "1.91"]):
        u, v = legendre(1 - r * r / 2)
        rows.extend([u[:8] + [r**-p], v[:8] + [p * r ** (-p - 2)]])
    for r in map(F, [".5838", "2"]):
        u, v = legendre(1 - r * r / 2)
        rows.append(u[:8] + [r**-p])
    q = solve(rows)
    h = 25 * q[0] - sum(q) + F(".01645") * abs(q[1])
    v = BUDGET * sum(q[k] ** 2 / b[k] for k in range(2, 8))
    return h, v


def certify():
    b = hermite(["1.9421", "1.7008", "1.2906", ".7477"], 1)
    require(25 * b[0] - sum(b) > F("19.48"), "constant term")
    require(BUDGET * sum(b[1:]) < 1, "potential")
    for p, M in {2: 22, 3: 27, 4: 40, 6: 104, 8: 300}.items():
        h, v = majorant(p, b)
        require(
            M > h and (M - h) ** 2 > v, ("radial sum", p, float(h) + float(v) ** 0.5)
        )
        print("Inverse chord powers", p, "row sum <", M)
    r = F(".007")
    d = F("1.000025")
    k = F(".983")
    require(
        d * d * (1 - r * r) > 1 and ((1 - k) * F(".5838")) ** 2 > 2 * (r * d) ** 2,
        "chord ratios",
    )
    require(F("53") ** 2 > 40**2 + 4 * 300 and F("17.321") ** 2 > 300, "fourth power")
    require(F("28.87") ** 2 > 27**2 + 104, "third power")
    L = (
        6 * d**3 * (53 + F("17.321")) / k**4
        + 6 * d**4 * F("28.87") / k**3
        + 3 * r * d**5 * 22 / k**2
    )
    require(L < 640, "third differential")
    require(F("18.48") / 4 - 640 * r >= F(".14"), "centered chart")
    a = F(".004")
    require(d * r / 2 < a and (F("3.97") + a) ** 2 < 25 - F("9.17"), "rotation matrix")
    loss = a / (F("3.97") - a)
    require(F("4.62") / (1 + loss * loss) > F("4.61"), "gauge change")
    require(
        F("4.61") - 640 * r / 2 > F("2.3") and F("2.3") - 640 * r / 2 >= F(".06"),
        "local chart",
    )
    print(
        "Hessian Lipschitz bound 640. Uniform slice radius .0035, 25 directions above .06."
    )


if __name__ == "__main__":
    certify()
