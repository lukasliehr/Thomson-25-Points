"""Finite rational proof of a uniform positive index bound for the Thomson Hessian."""

from pathlib import Path
import sys, json
from fractions import Fraction as Q

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from single.check import (
    pos,
    R,
    sub,
    compose,
    derivative,
    legendre,
    power,
    mul,
    scale,
    need,
    add,
)

S = 10**11
U = Q("243.812760299")
t = sub([1], scale(power(R, 2), Q(1, 2)))
s = sub([1], mul(t, t))


def weight(k):
    return Q(2, (k - 1) * k * (k + 1) * (k + 2))


def coherence(k):
    u = legendre([0] * k + [1], [0, 1])
    v = derivative(derivative(u))
    p = compose(v, t)
    v = derivative(v)
    q = compose(v, t) if v else [Q(0)]
    v = derivative(v)
    r = compose(v, t) if v else [Q(0)]
    A = scale(
        add(
            sub(mul(mul(s, s), r), scale(mul(mul(t, s), q), 4)),
            scale(mul(add([1], mul(t, t)), p), 2),
        ),
        weight(k),
    )
    B = scale(sub(mul(s, q), mul(t, p)), 4 * weight(k))
    return add(mul(A, A), mul(B, B))


def coeff(data):
    mu, h = data
    need(all(type(v) is int for v in [mu, *h]) and mu > 0 and min(h[1:]) >= 0)
    return mu, legendre(h, t), (2 * mu * U - 625 * h[0] + 25 * sum(h)) / S


def projectors(blocks):
    rho = [1] * 14
    counts = []
    for k, b in enumerate([434, 344, 394, 556, 543, 499], 2):
        mu, g, bound = coeff(blocks[str(k)])
        counts.append(pos(sub([mu], mul(R, add(g, scale(coherence(k), S))))))
        d = 2 * k + 1
        high = Q(b, 1000) * 25
        need(
            high > Q(50, d)
            and (high - Q(50, d)) ** 2 > Q(d - 1, d) * (bound + 50 - Q(2500, d))
        )
        rho[k] = Q(b, 1000)
    return rho, counts


def figure(main, rho):
    mu, h, q = main
    need(
        len(h) == len(q) == 14 and q[0] == q[1] == 0 and all(type(v) is int for v in q)
    )
    m, g, base = coeff([mu, h])
    y = mul(s, compose(derivative(derivative(legendre(q, [0, 1]))), t))
    L, H, D, z = Q("10.68"), Q("13.971"), Q("11.422"), Q(21)
    need(L < Q("16.578") / 2 + Q("19.14") / 8 and H > Q("27.941") / 2)
    need(2 * D >= Q("24.859") - Q("2.015"))
    r2 = power(R, 2)
    r3 = power(R, 3)
    r6 = power(R, 6)
    w = scale(r2, Q(1, 4))
    A = add([1], power(sub([2], w), 2))
    A = add(A, scale(mul(add([1], w), r3), L + H - 2 * z))
    B = scale(mul(sub([1], w), r3), 3 * D)
    rest = sub(sub(scale(power(R, 5), m), mul(g, r6)), scale(A, S))
    cross = sub(mul(y, r6), scale(B, S))
    counts = [pos(add(rest, cross)), pos(sub(rest, cross))]
    correction = Q(0)
    for k in range(2, len(h)):
        if h[k] == 0:
            need(q[k] == 0)
            continue
        correction += Q(625) * rho[k] * q[k] ** 2 / (4 * S * h[k] * weight(k))
    value = 50 * L * H - base - correction
    return value, counts


def verify(data):
    rho, counts = projectors(data["blocks"])
    low, more = figure(data["main"], rho)
    need(low > 11080)
    for k, tau in [(26, ".05")]:
        u = Q(tau)
        need((k - 1) * 21**2 + (48 - k) * (42 * u - u**2) < 11080)
    print("Bernstein intervals", counts + more)
    print("42 tr(H) - tr(H^2) > 11080. At least 26 eigenvalues > .05.")


if __name__ == "__main__":
    verify(json.loads((HERE / "coefficients.json").read_text()))
