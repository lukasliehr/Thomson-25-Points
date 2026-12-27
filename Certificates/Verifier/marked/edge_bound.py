"""Upper chord bound for pairs lying in the same supporting plane."""

from math import comb, isqrt
from pathlib import Path
import json
from check import N, Q, r, s, t, require, legendre, linear_cost, residual, bernstein, positive


def check_slab(d):
    lo, hi = Q(d["lo"], 10000), Q(d["hi"], 10000)
    require(0 < lo < hi < 2, "chord interval")
    h = [Q(x, 2**40) for x in d["h"]]
    g = [Q(x, 2**40) for x in d["g"]]
    require(len(g) + 1 == len(h) and min(h[1:]) > 0, "cap shift")
    p2 = 1 - lo**2 / 4
    bound = Q(1 + isqrt(int(p2 * 10**16)), 10**8)
    require(bound * bound >= p2 and bound > Q(795, 1000), "cap range")
    positive(legendre(g, r), [(-1, bound)])

    # Legendre coefficients of (r-x)g(x). Here r is the cap height.
    e = [r * b for b in g] + [0]
    for j, b in enumerate(g):
        e[j + 1] -= b * Q(j + 1, 2 * j + 1)
        if j:
            e[j - 1] -= b * Q(j, 2 * j + 1)
    L, _ = linear_cost(h, [Q(x, 2**80) for x in d["q"]], d["lmax"], r, 0 * t)
    benefit = -(N - 2) * e[0] - sum((e[j] / 2 + L[j]) * e[j] / h[j] for j in range(1, len(h)))
    require(benefit.degrees()[1] == 0, "unexpected dependence on s")
    x, y = 1 - hi**2 / 2, 1 - lo**2 / 2
    B = bernstein(benefit, [(Q(795, 1000), bound), (0, 0), (x, y)])[:, 0, :]
    # Minimize over the Bernstein index of the cap height, retaining t.
    n = B.shape[1] - 1
    lower = (
        sum(min(B[:, j]) * comb(n, j) * (t - x) ** j * (y - t) ** (n - j) for j in range(n + 1))
        / (y - x) ** n
    )
    # Return r to its role as a chord from the marked pair.
    R = residual(d, 1 / lo) + r**3 * s**3 * lower
    return positive(R, [(Q(5838, 10000), 2)] * 2 + [(x, y)])


def verify(data):
    hi = 12140
    for d in data:
        require(d["hi"] == hi, "gap in chord intervals")
        leaves = check_slab(d)
        hi = d["lo"]
        print(f"All cofacial chords < {hi}/10000 ({leaves} terminal rectangles)", flush=True)
    require(hi == 11750, "incomplete cofacial intervals")


if __name__ == "__main__":
    verify(json.loads(Path(__file__).with_name("edge_bound.json").read_text()))
