"""Small nonradial part of a first moment of inverse-cube forces."""

from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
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
)
from spectral.check import hermite


def verify():
    coeff = [0, 729783393, 131860163, 40975431, 13407663, 3925593, 379297, -736497]
    y = [Q(x, 10**9) for x in coeff]
    lam = Q(88688709, 10**9)
    eps = Q(".0018")
    t = sub([1], scale(power(R, 2), Q(1, 2)))
    p = compose(derivative(legendre(y, [0, 1])), t)
    a = sub(sub(power(R, 2), [lam]), mul(power(R, 3), p))
    boxes = pos(
        sub(scale(power(R, 6), eps * eps), mul(sub([1], power(t, 2)), power(a, 2)))
    )
    b = hermite(["1.9421", "1.7008", "1.2906", ".7477"], 1)
    val = sum(k * (k + 1) * y[k] ** 2 / (2 * b[k]) for k in range(2, 8))
    spare = Q(".328") - 24 * eps - Q(".01645") * abs(y[1])
    need(spare > 0 and spare * spare > Q(".479") * val)
    need(Q("26.852") ** 2 + Q(".164") ** 2 < Q("26.853") ** 2)
    print(
        "Off-diagonal norm < .164, projection norm < 26.853, Bernstein intervals", boxes
    )


if __name__ == "__main__":
    verify()
