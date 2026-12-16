"""Rational derivative shifts for the marked three- and four-point tests."""

from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mpoly_ctx
from geometry import need
from math import comb

U = Q(243812760299, 10**9)


def pos(P, a, b, k=0):
    t = P(Poly([(a + b) / 2, (b - a) / 2]))
    if t[0] > sum(abs(x) for x in t.coeffs()[1:]):
        return 1
    need(k < 40)
    return pos(P, a, (a + b) / 2, k + 1) + pos(P, (a + b) / 2, b, k + 1)


def legendre(L):
    x = Poly([0, 1])
    P = [Poly([1]), x]
    for j in range(1, L):
        P.append(((2 * j + 1) * x * P[j] - j * P[j - 1]) / (j + 1))
    return P


def asq(v):
    return [asq(x) for x in v] if type(v) is list else Q(v, 2**48)


def decode(row):
    return [asq(row[key]) for key in ["h", "e", "f", "c", "y"]]


def univariate(row, vhi):
    h, e, f, c, y = decode(row)
    need(len(c) == len(y) == len(vhi) and all(len(a) == len(c) for a in e + f))
    need(min(h[1:]) > 0 and len(h) - 1 == len(e) >= len(f))
    r = Poly([0, 1])
    t = 1 - r * r / 2
    P = legendre(len(e))
    H = sum(a * p for a, p in zip(h, P))
    boxes = pos(1 - r * H(t), 0, Q(2))
    for j, v in enumerate(vhi):
        R = 1 + r * (sum(e[i][j] * P[i + 1](t) for i in range(len(e))) - y[j])
        T = c[j] + r**3 * sum(f[i][j] * P[i + 1].derivative()(t) for i in range(len(f)))
        for p in (R, r**4 * R**2 - v * v * (1 - t * t) * T**2):
            boxes += pos(p, Q(5838, 10000), Q(2))
    print("univariate checks", boxes)


def dot(a, b):
    return sum(u * v for u, v in zip(a, b))


def ev(P, t):
    y = 0
    for c in reversed(P.coeffs()):
        y = t * y + c
    return y


def lower(S, r0):
    # degree 9 Taylor minorant of S^(-3/2), centered at r0^2.
    return (
        sum(
            Q((-1) ** i * (2 * i + 1) * comb(2 * i, i), 4**i) * (S / r0**2 - 1) ** i
            for i in range(10)
        )
        / r0**3
    )


def polynomial(row, links, T, R0):
    h, e, f, c, y = decode(row)
    b = len(c)
    N = 25 - b
    X = [[int(j in links[i]) for j in range(b)] for i in range(b)]
    for i in range(b):
        X[i][i] -= sum(T[i][j] for j in links[i])
    # V and W are the tangent-to-point and tangent-to-tangent dot products.
    V = [[dot(X[i], T[j]) for j in range(b)] for i in range(b)]
    W = [[dot(V[i], X[j]) for j in range(b)] for i in range(b)]
    out = N * ((N - 1) * h[0] - sum(h[1:])) / 2 + N * sum(y) - U
    P = legendre(len(e))
    for i in range(b):
        for j in range(i, b):
            t = T[i][j]
            if i != j:
                S = 2 - 2 * t
                out += (S + c[i] * V[i][j] + c[j] * V[j][i]) * lower(S, R0[i][j])
            loss = 0
            for l, p in enumerate(P[1:]):
                loss += e[l][i] * e[l][j] * ev(p, t) / h[l + 1]
                if l < len(f):
                    u, v = V[i][j], V[j][i]
                    loss += (
                        (
                            e[l][j] * f[l][i] * u
                            + e[l][i] * f[l][j] * v
                            + f[l][i] * f[l][j] * W[i][j]
                        )
                        * ev(p.derivative(), t)
                        + f[l][i] * f[l][j] * u * v * ev(p.derivative().derivative(), t)
                    ) / h[l + 1]
            out -= loss / (2 if i == j else 1)
    return out


def path_poly(row):
    ctx = fmpq_mpoly_ctx.get(("x", "y", "z", "s", "t", "D"))
    x, y, z, s, t, D = ctx.gens()
    lens = [[0, x, t, D], [x, 0, z, s], [t, z, 0, y], [D, s, y, 0]]
    T = [[1 - lens[i][j] * Q(1, 2) for j in range(4)] for i in range(4)]
    R0 = [
        [Q(3, 5) if abs(i - j) == 1 else Q(6, 5) if abs(i - j) == 3 else Q(1) for j in range(4)]
        for i in range(4)
    ]
    return polynomial(row, [[1], [0, 2], [1, 3], [2]], T, R0)
