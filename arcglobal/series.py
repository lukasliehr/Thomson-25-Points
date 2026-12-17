"""Signed estimates on displaced spinor centers. All polynomial tests are rational."""

import sys
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flint import arb as A

from softplus.signed import F, Poly, bernstein, count, need, polynomials


def estimates(a0, b0, d0, e0, f0):
    yield from polynomials(a0, b0, d0)
    x = Poly({(1, 0): F(1)})
    u = Poly({(0, 1): F(1)})
    R = 1 + x * u
    v = R**3
    a = F(1, 2) * (R**2 - 1 - x * x)
    b2 = x * x - a * a
    h = F(1, 10) * (11 * R**2 - 1 + x * x)

    def residual(m):
        return 1 + a + v * m

    # In the linear-in-y estimate bound the gradient separately too.
    gx = -1 + 2 * a + F(3, 2) * x * x - F(9, 2) * a * a - 6 * a * x * x + 10 * a**3
    gy = -1 + 3 * a + F(3, 2) * x * x - F(15, 2) * a * a
    rx = residual(gx).shift(2)
    ry = (1 + v * gy).shift(2)
    yield (b0 * v) ** 2 - F(1, 25) * (rx * rx + b2 * ry * ry)
    # First- and third-degree numerator terms at a shifted center.
    j1 = (
        F(4, 5)
        - F(3, 5) * a
        + F(1, 5) * (3 * a * a - x * x)
        + F(1, 10) * (3 * x * x * a - 5 * a**3)
    )
    j3 = F(2, 5) - a * F(1, 5)
    e = (j1 * v - h + F(1, 5) * R**2).shift(3)
    f = (j3 * v - h + F(3, 5) * R**2).shift(1)
    gx = -1 + 2 * a + F(3, 2) * x * x - F(9, 2) * a * a
    gy = -1 + 3 * a
    rx = residual(gx).shift(1)
    ry = (1 + v * gy).shift(1)
    for sign in (-1, 1):
        yield e0 * v + sign * e
        t = f0 * v + sign * f
        yield t
        yield t * t - F(1, 25) * (rx * rx + b2 * ry * ry)


def verify(row):
    X, R, *coeff = [F(t, 10000) for t in row]
    need(X > 0 and 0 < R <= 1 and min(coeff) > 0)
    return sum(count(bernstein(poly, X), X, R) for poly in estimates(*coeff))


@lru_cache(maxsize=1)
def table():
    rows = {}
    count0 = 0
    for line in (HERE / "sectors.txt").read_text().splitlines():
        row = list(map(int, line.split()))
        count0 += verify(row)
        key = tuple(row[:2])
        need(key not in rows)
        rows[key] = [A(v) / 10000 for v in row]
    return rows, count0


def sector(x, y, c, inv, d):
    # Choose the narrowest applicable table rectangle, or the unsigned bound.
    X = x + c * y
    R = A(".5838") * inv / d
    xlo = int(float(X) * 20) * 500 + 500
    rlo = min(8500, max(3500, int(float(R) * 20) * 500))
    row = table()[0].get((xlo, rlo))
    if row and row[0] > X and row[1] < R:
        return row
    return None


def signed(x, s, psi, c, inv, d):
    row = sector(x, s * s, c, inv, d)
    if row is None:
        return None
    need(0 < s and 0 <= psi < 1 and 2 * psi * s + 2 * s * s < 1)
    X, R, a, b, h, e, f = row
    y = s * s
    c = max(A(1), c.upper())
    q = psi
    L = q + q**3 / 2
    W = A(".5") + 3 * q * q / 2 + 5 * q**4 / 8
    Z = 3 * q / 2 + 5 * q**3 / 2 + 7 * q**5 / 8
    root = (1 - 2 * q * s - 2 * y).sqrt()
    N = 2 - root
    deriv = (q * s + 2 * y) / root
    T3 = 1 + q * s + (1 + q * q / 2) * y + L * s * y
    T4 = T3 + W * y * y
    T5 = T4 + Z * s * y * y
    diff = (
        q * s
        + 2 * (1 + q * q / 2) * y
        + 3 * L * s * y
        + 4 * W * y * y
        + 5 * Z * s * y * y
    )
    # Higher coefficients of the numerator and higher powers of B.
    rest = (A(".2") + A(".8") * X) * c**3 * y + A(".2") * c**4 * y * y
    rest += q * s * (A(".6") * X * c * c + A(".2") * c**3 * y) + A(".2") * c * c * y
    rest += A(".2") * L * c * s * (1 + 1 / (R * R))
    rest += A(".2") * c / (R * R) * (N - T3) / y
    rest += (
        A(".2") * ((deriv - diff - 5 * (N - T5)) / R + X * (N - T4) / (R * R)) / (y * y)
    )
    # Remove the two odd terms via Young's inequality.
    E = q * e
    F0 = max(L.upper(), (q * c).upper()) * f
    aa = a + A(".15") * E
    bb = b * c + E / A(".6") + F0 * A(".225")
    dd = h * max((c * c).upper(), (2 * W).upper()) + rest + F0 / A(".90")
    return (
        aa,
        A("1.1") * bb + aa * (4 * X * c + 6 * c * c * y),
        dd + 11 * bb * c * c * y + aa * (4 * X * c**3 * y + c**4 * y * y),
    )


if __name__ == "__main__":
    rows, n = table()
    print("Signed sectors", len(rows), "Bernstein leaves", n)
