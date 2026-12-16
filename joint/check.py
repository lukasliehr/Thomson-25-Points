"""Joint restrictions. Inputs are exact rational certificate rows."""

from pathlib import Path
import json
from energy import path_poly, univariate, decode, Q
from geometry import m, A, need
from triangles import checktri
from hops import verify_hops
from geometry import verify as geometry


def path():
    geometry()
    row = json.loads(Path(__file__).with_name("path.json").read_text())
    vhi = [Q(k, 100) for k in [61, 67, 67, 61]]
    univariate(row, vhi)
    need(1 - (1 - (A - 2 * m) / 2) ** 2 < vhi[0] ** 2)
    need(4 - Q(9, 10) - (2 - (A - m) / 2) ** 2 < vhi[1] ** 2)
    need(m > 2 * max(abs(v) for v in decode(row)[3]) * max(vhi))
    P = path_poly(row)
    # Three coordinates in a simplex, followed by three interval coordinates.
    x, y, z, s, t, D = P.context().gens()
    T = P.compose(
        m + (A - 3 * m) * x,
        m + (A - 3 * m) * y,
        m + (A - 3 * m) * z,
        Q(111, 100) - Q(21, 100) * s,
        Q(111, 100) - Q(21, 100) * t,
        Q(131, 100) + Q(13, 100) * D,
    )
    # Lower affine bound. For negative monomials use a single factor.
    cost = [Q(0)] * 7
    for idx, v in T.terms():
        if sum(idx) == 0:
            cost[6] += v
        elif v < 0 or sum(idx) == 1:
            j = next(j for j in [3, 4, 5, 2, 0, 1] if idx[j])
            cost[j] += v
    gain = cost[6] + min(cost[:3] + [0]) + sum(min(x, 0) for x in cost[3:6])
    need(gain > Q(15, 1000))
    print("distance at least 3 implies chord > 1.2")


def triangle():
    row = json.loads(Path(__file__).with_name("triangle.json").read_text())
    need(checktri(row, Q(129, 100), Q(1155, 1000)) > Q(2, 1000))
    print("sum of squared chords in any triple > 1.29")


if __name__ == "__main__":
    path()
    triangle()
    verify_hops()
