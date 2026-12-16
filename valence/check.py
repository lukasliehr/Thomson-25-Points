"""Small exact proof that a 25-point minimizer has no trivalent hull vertex.

All inputs below are integers or rational numbers. The proof in README.md
reduces the geometry to eight univariate polynomial or radical tests.
"""

from pathlib import Path
import sys
from fractions import Fraction as Q
from math import comb
from itertools import combinations_with_replacement

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fan"))
from cover import add, mul, legendre, require


def row(*ints):
    return [Q(v, 10**12) for v in ints]


m = row(
    889390000541,
    676339531492,
    483682568612,
    323096758579,
    196208963430,
    106767907283,
    47373373055,
    16306646889,
    1775024638,
    0,
    0,
    2048487510,
    1285182443,
    1118586127,
)
e = row(
    0,
    -644953420871,
    -439700601083,
    -277555532414,
    -158266386727,
    -81850639644,
    -36658703720,
    -13828358994,
    -4290312058,
    0,
    0,
    1063404311,
    149375888,
    485733382,
)
q = row(
    73135377771,
    192880494451,
    248803882665,
    234561588391,
    172799074035,
    98161567320,
    39785823929,
    8920308236,
)
z = Q(877870186526, 10**12)
U = Q("243.8127603")
lo, hi = Q(".795"), Q(".958")
a, b = Q(".58"), Q("1.214")
k, p = Q(".2"), Q(".6325")
c = Q(".4")
X = [Q(0), Q(1)]
chord = [Q(1), Q(0), -Q(1, 2)]


def plus(*polys):
    t = [Q(0)]
    for f in polys:
        t = add(t, f)
    return t


def scale(d, f):
    return [d * u for u in f]


def square(f):
    return mul(f, f)


def evaluate(f, t):
    return sum(u * t**i for i, u in enumerate(f))


def bernstein(poly, lower, upper):
    n = len(poly) - 1
    shifted = [
        sum(poly[i] * comb(i, j) * lower ** (i - j) for i in range(j, n + 1))
        * (upper - lower) ** j
        for j in range(n + 1)
    ]
    return [
        sum(shifted[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    ]


def split(line):
    left, right = [line[0]], [line[-1]]
    while len(line) > 1:
        line = [(a + b) / 2 for a, b in zip(line, line[1:])]
        left.append(line[0])
        right.append(line[-1])
    return left, right[::-1]


def certify(lower, upper, *alternatives):
    """Prove that at each point at least one polynomial is nonnegative."""

    def test(rows, d):
        if any(min(r) >= 0 for r in rows):
            return 1
        require(d < 32)
        kids = list(zip(*(split(r) for r in rows)))
        return sum(test(child, d + 1) for child in kids)

    return test([bernstein(f, lower, upper) for f in alternatives], 0)


def verify():
    require(len(m) == len(e) > len(q) and e[0] == 0)
    require(min(m[1 : len(q) + 1]) > 0)
    require(all(v > 0 or v == u == 0 for v, u in zip(m[1:], e[1:])))
    require(2 * a * a >= Q(".82") ** 2 and 4 * (1 - lo * lo) < b * b)
    require(
        1 - a * a / 4 < hi * hi and 2 * lo * lo - 1 > Q(".26") and hi * hi < Q(".92")
    )
    ratio = (lo * lo / (1 - lo * lo)) / (4 / a**2 - 1)
    require(ratio > Q(".15"))  # > cos^2(3 pi/8)
    leaves = [
        certify(a, 2, add([1], scale(-1, mul(X, legendre(m, chord))))),
        certify(Q(".82"), 2, add([1], mul(X, add([-z], legendre(e, chord))))),
        certify(-1, hi, legendre(q, X)),
    ]
    # u[l](h) = Legendre coefficient l of (h-t) q(t)
    u = [[Q(0), j] for j in q + [Q(0)]]
    for j, w in enumerate(q):
        if j:
            u[j - 1][0] -= w * Q(j, 2 * j + 1)
        u[j + 1][0] -= w * Q(j + 1, 2 * j + 1)
    W0 = [-Q(".0035") + Q(".032") * lo, -Q(".032")]
    for h, v in combinations_with_replacement((lo, hi), 2):
        wt = [Q(0)] + [
            -evaluate(u[i], h) * evaluate(u[i], v) / m[i] for i in range(1, len(u))
        ]
        lower = (evaluate(W0, h) + evaluate(W0, v)) / 2
        leaves.append(certify(Q(".26"), Q(".92"), add([-lower], legendre(wt, X))))
    loss = sum(x * x / (2 * y) for x, y in zip(e[1:], m[1:]) if y)
    base = (276 * m[0] - 12 * sum(m[1:]) - loss + 21 * z - U) / 3
    D = scale(-24, u[0])
    for i in range(1, len(u)):
        J = legendre([0] * i + [1], X)
        D = plus(
            D, scale(-1 / m[i], mul(u[i], add(scale(e[i], J), scale(Q(1, 2), u[i]))))
        )
    # Check A(r)+c*((2p a_r-a_r^2-p^2)/k-1) >= -0.6276,
    # after multiplication by r*(4-r^2). The radical has positive sign.
    V = [4, 0, -1]
    P = mul(
        V,
        add(
            [1],
            mul(X, add([base + Q(".6276") - c * (1 + p * p / k)], legendre(e, chord))),
        ),
    )
    P = add(P, [0, 0, 0, -c / k])
    S = [0, 0, 2 * c * p / k]
    leaves.append(certify(a, b, P, add(mul(square(S), V), scale(-1, square(P)))))
    # Check D(h)+W0(h)+c*(2p b_h-k b_h^2) >= 0.6278.
    V = [1, 0, -1]
    P = add(mul(V, plus(D, W0, [-Q(".6278")])), [0, 0, -c * k])
    S = [0, 2 * c * p]
    leaves.append(certify(lo, hi, P, add(mul(square(S), V), scale(-1, square(P)))))
    print(
        "Trivalent hull vertex excluded. Bernstein intervals",
        leaves,
        "total",
        sum(leaves),
    )
    print("Lower bound under this hypothesis", U + 3 * Q(".0002"))


if __name__ == "__main__":
    verify()
