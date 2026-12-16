"""One-label inequalities for the sublevel, using exact rational polynomials."""

from fractions import Fraction as Q
from pathlib import Path
from math import lcm
import json, sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fan.cover import add, mul, legendre
from metricplus.centroid import positive

U = Q("243.812760299")
S = 10**11
R = [Q(".5838"), Q("1.4162")]


def need(ok):
    if not ok:
        raise ArithmeticError("invalid single-label certificate")


def scale(p, c):
    return [c * x for x in p]


def sub(p, q):
    return add(p, scale(q, -1))


def power(p, n):
    t = [Q(1)]
    for _ in range(n):
        t = mul(t, p)
    return t


def compose(p, t):
    v = [p[-1]]
    for x in p[-2::-1]:
        v = add(mul(v, t), [x])
    return v


def derivative(p):
    return [x * j for j, x in enumerate(p) if j]


def pos(p):
    d = lcm(*(x.denominator for x in p))
    return positive(scale(p, d))


def target(name, cos2):
    # Return r^6 times the requested per-point contribution.
    r2 = power(R, 2)
    h = sub([1], scale(r2, Q(1, 4)))
    t = sub([1], scale(r2, Q(1, 2)))
    if name in ("low", "high"):
        return mul(
            power(R, 3), scale(sub(t, scale(h, 3 * cos2)), 1 if name == "low" else -1)
        )
    if name == "rep":
        return power(R, 3)
    if name == "inv4":
        return r2
    if name == "inv6":
        return [Q(1)]
    if name == "lap":
        return mul(power(R, 3), add([1], scale(r2, Q(1, 4))))
    if name == "minus":
        return scale(power(R, 5), -1)
    if name == "0":
        return power(R, 5)
    if name == "1":
        return mul(power(R, 5), add([1], scale(h, cos2)))
    if name == "tmin":
        return scale(mul(power(R, 5), add([1], scale(h, cos2))), -1)
    if name == "ray":
        return scale(mul(power(R, 5), h), 1 - 2 * cos2)
    raise ValueError(name)


def check(name, data):
    mu, g, c, p, q = data
    need(len(g) == len(p) == len(q) >= 3 and p[0] == q[0] == q[1] == 0)
    need(
        all(type(x) is int for x in [mu, *g, c, *p, *q]) and mu > 0 and min(g[1:]) >= 0
    )
    C = Q(0)
    for k in range(1, len(g)):
        n = p[k] ** 2 + Q((k - 1) * k * (k + 1) * (k + 2), 2) * q[k] ** 2
        if g[k]:
            C += n / (2 * g[k])
        else:
            need(n == 0)
    t = sub([1], scale(power(R, 2), Q(1, 2)))
    counts = [pos(sub([mu], mul(R, legendre(g, t))))]
    z = sub(legendre(p, t), [c])
    w = mul(
        sub([1], mul(t, t)), compose(derivative(derivative(legendre(q, [0, 1]))), t)
    )
    for k in (0, 1):
        a = add(z, scale(w, 2 * k - 1))
        v = add(scale(power(R, 5), mu), mul(a, power(R, 6)))
        counts.append(pos(sub(v, scale(target(name, k), S))))
    result = (mu * U - 276 * g[0] + 12 * sum(g[1:]) + C - 24 * c) / S
    return result, counts


LIMITS = {
    "low": "-1.795",
    "high": "25.637",
    "0": "20.235",
    "minus": "-18.822",
    "1": "26.852",
    "ray": "2.066",
    "rep": "23.96",
    "lap": "28.996",
    "inv4": "32.723",
    "inv6": "78.618",
    "tmin": "-23.744",
}


def verify():
    data = json.loads((HERE / "coefficients.json").read_text())
    need(set(data) == set(LIMITS))
    for name, row in data.items():
        limit, counts = check(name, row)
        need(limit < Q(LIMITS[name]))
        print(name, "strict upper", LIMITS[name], "Bernstein intervals", counts)


if __name__ == "__main__":
    verify()
