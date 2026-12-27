"""One-pole force comparisons. All sign tests use exact integers or rationals."""

from fractions import Fraction as Q
from functools import lru_cache
import json
import lzma
from math import comb, factorial, lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fan.cover import add, mul, legendre

U = Q("243.8127603")
LOW = Q(".5838")


def check(flag, why):
    if not flag:
        raise ArithmeticError(why)


class P:
    """Rational polynomial in r, with low-order coefficient first."""

    def __init__(self, a):
        self.v = a if isinstance(a, list) else [Q(a)]
        while len(self.v) > 1 and self.v[-1] == 0:
            self.v.pop()

    def __neg__(self):
        return P([-z for z in self.v])

    def __add__(self, p):
        return P(add(self.v, p.v if isinstance(p, P) else [p]))

    def __sub__(self, p):
        return self + (-p)

    def __rsub__(self, p):
        return p + (-self)

    def __mul__(self, p):
        return P(mul(self.v, p.v if isinstance(p, P) else [p]))

    def __pow__(self, n):
        check(type(n) is int and n >= 0, "power")
        a = P(1)
        for _ in range(n):
            a = a * self
        return a

    __radd__ = __add__
    __rmul__ = __mul__


@lru_cache(maxsize=256)
def shift(n, L, D, S):
    return [
        [comb(j, i) * L ** (j - i) * D**i * S ** (n - j) for i in range(j + 1)]
        for j in range(n + 1)
    ]


@lru_cache(maxsize=128)
def weights(n):
    v = [factorial(n) // comb(n, j) for j in range(n + 1)]
    return [[comb(i, j) * v[j] for j in range(i + 1)] for i in range(n + 1)]


def bern(poly, lo=LOW, hi=Q(2)):
    n = len(poly.v) - 1
    s = lcm(lo.denominator, hi.denominator)
    u = shift(n, int(lo * s), int((hi - lo) * s), s)
    scale = lcm(*(q.denominator for q in poly.v))
    a = [0] * (n + 1)
    for row, q in zip(u, poly.v):
        z = q.numerator * (scale // q.denominator)
        if z:
            for i, c in enumerate(row):
                a[i] += c * z
    return [sum(c * z for c, z in zip(row, a)) for row in weights(n)]


def split(b):
    left, right = [], []
    while b:
        left.append(b[0] << (len(b) - 1))
        right.append(b[-1] << (len(b) - 1))
        b = [a + c for a, c in zip(b, b[1:])]
    return left, right[::-1]


def certify(*polys, lo=LOW, hi=Q(2)):
    check(LOW <= lo < hi <= 2, "interval")

    def cover(rows, d, z):
        if any(min(u) >= 0 for u in rows):
            return 1
        check(
            d < 50 and any(max(u) >= 0 for u in rows),
            ("poly", float(lo + (hi - lo) * Q(z, 2**d))),
        )
        pairs = [split(u) for u in rows]
        return sum(cover(half, d + 1, 2 * z + j) for j, half in enumerate(zip(*pairs)))

    return cover([bern(p, lo, hi) for p in polys], 0, 0)


r = P([0, 1])
t = 1 - Q(1, 2) * r**2
c = 1 - Q(1, 4) * r**2


def L(a):
    return P(legendre(a, t.v))


def pair(a, alpha, beta, g, h, j, k):
    A = a - r * L(g)
    B = c * (beta - r * L(add(j, k)))
    C = -beta * c - (1 - c) * r * L(add(j, [-x for x in k]))
    W = c * (alpha - r * L(h)) ** 2
    checks = certify(A + B) + certify((A + B) ** 2 - W)
    for lin, quad in [(A, B), (A + C, B - C)]:
        checks += certify(lin)
        checks += certify(-quad, W - 4 * quad**2, 4 * lin * quad - W)
    return checks


def derivative(order, values):
    q = legendre([0] * order + values, [0, 1])
    for _ in range(order):
        q = [(i + 1) * v for i, v in enumerate(q[1:])]
    out = P(0)
    for x in reversed(q):
        out = out * t + x
    return out


def spoke(a, alpha, beta, g, h, j, k, q, d, z, force, kind, x):
    core = a + alpha * c + beta * t * c
    extra = L([0] + q) - z - Q(1, 2) * (sum(g) + sum(h) * t + (sum(j) + sum(k)) * t**2)
    if kind in ("near", "far"):
        a0 = core + r * extra
        a1 = a0 + r
        f, g = (a1, a0) if kind == "near" else (a0, a1)
        return certify(f, hi=x) + certify(g, lo=x)
    if kind == "tilted":
        p = r * (core + r * extra)
        v = r**3 * (derivative(1, d) + Q(".365")) - force - Q(1, 2) * r**2
        return certify(p) + certify(p**2 - c * v**2)
    if kind == "trace":
        return certify(r * r * (core + r * extra) - 1 - Q(1, 4) * r**2)
    if kind in ("op", "floor", "ray", "min", "max"):
        shift = (1 - t**2) * derivative(2, d)
        cnt = 0
        for sign in (-1, 1):
            p = core + r * (extra + sign * shift)
            if kind in ("op", "floor"):
                p = p + (1 if kind == "floor" else -1) * (1 + Q(1, 2) * (1 + sign) * c)
            elif kind == "ray":
                p = p + sign * c
            else:
                p = r * r * p + (1 if kind == "min" else -1) * (
                    Q(3, 2) * (1 + sign) * c - t
                )
            cnt += certify(p)
        return cnt
    check(
        kind in ("lower", "upper") and x.denominator == 1 and 1 <= x <= 8, "power type"
    )
    return certify(
        (core + r * extra) * r ** (int(x) - 1) + (1 if kind == "lower" else -1)
    )


def positive(M):
    n = len(M)
    for i in range(n):
        check(M[i][i] > 0, ("pivot", i, float(M[i][i])))
        for j in range(i + 1, n):
            if M[j][i]:
                q = Q(M[j][i], M[i][i])
                for k in range(i + 1, j + 1):
                    M[j][k] -= q * M[k][i]


def frames(g, h, j, k, q, d, loss, m0):
    n = len(g) - 1
    J = j + [0, 0]
    K = k + [0]
    H = h + [0]

    def scale(l, m):
        return Q(factorial(l + m), factorial(l - m) * (1 if m == 0 else 2))

    for m in range(n + 1):
        z = [[Q(0)] * (n + 1) for _ in range(n + 1)]
        T = [{} for _ in z]
        for l in range(m, n + 1):
            if l < n:
                T[l][l + 1] = Q(l + 1 + m, 2 * l + 1)
            if l > m:
                T[l][l - 1] = Q(l - m, 2 * l + 1)
        for l in range(m, n + 1):
            h2 = scale(l, m)
            z[l][l] += g[l] * h2
            for i, u in T[l].items():
                val = H[l] * u * h2 / 2
                z[l][i] += val
                z[i][l] += val
                for a, v in T[i].items():
                    val = J[l] * u * v * h2 / 2
                    z[l][a] += val
                    z[a][l] += val
                for a, v in T[l].items():
                    z[i][a] += K[l] * u * v * h2
        if not m:
            base = 288 * z[0][0] - sum(loss)
            z[0][0] = 2 * loss[0]
            for l in range(1, n + 1):
                z[0][l] = z[l][0] = 24 * z[l][0] - q[l - 1]
            positive(z)
        elif m == m0:
            z[0][0] = 2 * loss[1]
            for l in range(m, n + 1):
                z[0][l] = z[l][0] = -scale(l, m) * d[l - m]
            ids = [0] + list(range(m, n + 1))
            positive([[z[i][j] for j in ids] for i in ids])
        else:
            positive([v[m:] for v in z[m:]])
    return base


def evaluate(row):
    a, alpha, beta, force, z, g, h, j, k, q, d, loss = (
        [Q(z, row["scale"]) for z in row[name]]
        if isinstance(row[name], list)
        else Q(row[name], row["scale"])
        for name in [
            "a",
            "alpha",
            "beta",
            "force",
            "z",
            "g",
            "h",
            "j",
            "k",
            "q",
            "d",
            "loss",
        ]
    )
    kind, x = row["kind"], Q(row["x"])
    m0 = (
        1
        if kind == "tilted"
        else 2
        if kind in ("op", "floor", "ray", "min", "max")
        else 0
    )
    n = len(g) - 1
    check(
        a > 0 and n >= 2 and len(h) == len(k) == len(q) == n and len(j) == n - 1,
        "dimensions",
    )
    check(len(loss) == 2 and len(d) == (n + 1 - m0 if m0 else 0), "shift dimensions")
    check(m0 or loss[1] == 0, "extra shift")
    base = frames(g, h, j, k, q, d, loss, m0)
    n1 = pair(a, alpha, beta, g, h, j, k)
    n2 = spoke(a, alpha, beta, g, h, j, k, q, d, z, force, kind, x)
    return (
        base + 24 * z - a * U - (Q(".365") * Q(".01645") if kind == "tilted" else 0),
        n1,
        n2,
    )


# All targets are strict lower bounds on the signed sum, including
# negative signs for upper bounds on positive quantities.
TARGETS = [
    ("lower", "1", "19.14"),
    ("upper", "1", "-19.917"),
    ("upper", "2", "-19.59"),
    ("lower", "3", "16.578"),
    ("upper", "3", "-22.969"),
    ("upper", "4", "-31.113"),
    ("upper", "6", "-73.773"),
    ("upper", "8", "-202.121"),
    ("min", "0", "2.015"),
    ("max", "0", "-24.859"),
    ("trace", "0", "-27.941"),
    ("floor", "0", "24.103"),
    ("op", "0", "-26.472"),
    ("ray", "0", "-2"),
    ("tilted", "0", "-.105"),
    ("near", ".838", "0"),
    ("near", ".908", "1"),
    ("far", "1.63", "4"),
    ("far", "1.688", "3"),
    ("far", "1.752", "2"),
    ("far", "1.818", "1"),
    ("far", "1.903", "0"),
]


def verify():
    data = json.loads(lzma.decompress((HERE / "radial.xz").read_bytes()))
    check(len(data) == len(TARGETS), "row count")
    total = 0
    for row, (kind, parameter, limit) in zip(data, TARGETS):
        check(row["kind"] == kind and Q(row["x"]) == Q(parameter), "target")
        bound, a, b = evaluate(row)
        check(bound > Q(limit), (kind, parameter))
        total += a + b
        print(kind, parameter, "strict lower", limit, "Bernstein intervals", a, b)
    check(Q("26.472") ** 2 + Q(".105") ** 2 < Q("26.473") ** 2, "operator norm")
    print("Verified", len(data), "one-pole comparisons in", total, "terminal intervals")


if __name__ == "__main__":
    verify()
