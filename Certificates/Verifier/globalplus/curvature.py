"""Global lower bound on conformal curvature at any 25 distinct directions."""

import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from metricplus.centroid import add, legendre, mul, positive

S = 10**12
G = [
    881308957541,
    653349794632,
    451249174338,
    286031132468,
    162154012222,
    78454031802,
    29328159803,
    6343099705,
    -306324542,
    221555545,
    1861917222,
    2237124999,
    1402401809,
    477229801,
]
J = [
    -413468391539,
    -248367276395,
    -113144780916,
    -15337097809,
    36942097141,
    50355527076,
    39686784909,
    16693338205,
    1144664636,
    -10533546961,
    -6241098132,
    -5958098905,
]
K = [
    436613084578,
    316821800534,
    210044370607,
    129240676280,
    73907310926,
    42778849244,
    29523936630,
    21019077310,
    17856001687,
    8216311304,
    6680482934,
    -157951359,
    1262945648,
]
DELTA = 3905235826047


def check(ok):
    if not ok:
        raise ArithmeticError("curvature comparison")


def verify():
    n = len(G) - 1
    check(n >= 2 and len(J) == n - 1 and len(K) == n and DELTA > 0)
    # r=2z. Test the three extrema of the squared projections.
    g, j, k = (legendre(row, [1, 0, -2]) for row in (G, J, K))
    a = add([S], mul([0, -2], g))
    boxes = [
        positive(a),
        positive(add(a, mul([0, -2, 0, 2], add(j, k)))),
        positive(add(add(a, [0, 0, -S]), mul([0, 0, 0, -2], add(j, [-x for x in k])))),
    ]
    # Degree zero is a constant. In the first even block use 1 instead of S_00=25.
    g, j, k = G, J + [0, 0], K + [0, 0]
    off0 = Q(j[0], 3) + Q(j[2], 15) + Q(2 * k[1], 9)
    b = 25 * off0 - Q(sum(J) + sum(K), 3)
    pivots = 1
    for m in range(n + 1):
        for start in (max(m, 1), max(m, 1) + 1):
            previous = 2 * DELTA
            square = b * b if m == 0 and start == 2 else Q(0)
            for l in range(start, n + 1, 2):
                u = 2 * l + 1
                A = (l + 1) ** 2 - m * m
                B = l * l - m * m
                d = g[l] + j[l] * (Q(A, u * (u + 2)) + Q(B, u * (u - 2)))
                d += k[l + 1] * Q(A, (u + 2) ** 2) + k[l - 1] * Q(B, (u - 2) ** 2)
                previous = d - square / previous
                check(previous > 0)
                pivots += 1
                if l + 2 <= n:
                    off = (
                        Q(j[l], 2 * u * (u + 2))
                        + Q(j[l + 2], 2 * (u + 2) * (u + 4))
                        + Q(k[l + 1], (u + 2) ** 2)
                    )
                    square = A * ((l + 2) ** 2 - m * m) * off**2
    constant = g[0] + Q(j[0], 3) + Q(k[1], 9)
    diag = sum(g) + Q(sum(j) + sum(k), 3)
    lower = (625 * constant - 25 * diag - 2 * DELTA) / (2 * S)
    check(pivots == 1 + n * (n + 3) // 2 and lower > Q("204.9"))
    print("Bernstein intervals", boxes, "rational pivots", pivots)
    print("Universal conformal curvature >", lower, "> 204.9")


if __name__ == "__main__":
    verify()
