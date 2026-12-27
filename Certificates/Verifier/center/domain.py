"""Small rational normalizations with one or two omitted points."""

from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from spectral.check import hermite, require
from tube.moments import legendre, solve


def bounds(two=False):
    b = hermite(["1.9421", "1.7008", "1.2906", ".7477"], 1)
    K = F(".47" if two else ".43")
    eta = F(".321")
    h2 = F(".8975")
    require(1 - h2 < eta * eta and 1 + F(".795") == 2 * h2, "pole")
    w = F(5, 4)
    rows = []
    for s in map(F, [0, 1, 2, 3]):
        p, _ = legendre(s)
        rows.append(
            [p[k] for k in (0, 2, 4, 6)] + [(K * K - s * s) * (1 - w * s * s) ** 2]
        )
    even = solve(rows)
    rows = []
    for s in map(F, [0, 1, 2]):
        _, d = legendre(s)
        rows.append([d[k] for k in (1, 3, 5)] + [(1 - w * s * s) ** 2])
    odd = solve(rows)
    norm = sum(a * a / b[k] for k, a in zip((2, 4, 6), even[1:]))
    norm += (2 * K * K * eta) ** 2 * sum(
        k * (k + 1) * a * a / (2 * b[k]) for k, a in zip((1, 3, 5), odd)
    )
    room = 25 * even[0] - (2 if two else 1) * K * K * (1 + 2 * eta)
    require(room > 0 and room * room > F(".479") * norm, "third anchor")
    if two:
        require(
            9 * F("1.195") ** 2 > F("8.54") + F(".8") * F(".017") + 25 * F(".4") ** 2,
            "retained pole",
        )
    H = F("1.18" if two else "1.156")
    t = F(".63" if two else ".58")
    require(2 * K * K < 1 and H * H * h2 * (1 - K * K * h2) > 1, "height bound")
    require(H * H < 1 + t * t, "boost bound")
    sep = F(".5838")
    require(sep > (H + t) * F(".322" if two else ".336"), "normalized separation")
    require(
        (2 / sep) ** 2 * (1 + K) < F("5.71" if two else "5.43") ** 2 * (1 - K),
        "coordinate radius",
    )
    require(2 / sep < F("3.43"), "two charts")
    if two:
        print(
            "40 coordinates. Complex radius < 3.43, boost norm < .63, normalized separation > .322."
        )
        return
    print(
        "42 coordinates. Complex radius < 5.43, boost norm < .58, normalized separation > .336."
    )


if __name__ == "__main__":
    bounds()
