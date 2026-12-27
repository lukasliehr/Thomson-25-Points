"""Additional pair certificates for graph distances four and five."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from marked.check import require, positive, Q
from marked.check import linear_cost, minorant, base, N, U, r, s, t, a, b


def linear_band(row, lo, d4):
    hi = row["hi"]
    require(row["lo"] == lo and lo < hi < 20000, "interval gap")
    lo, hi = Q(lo, 10000), Q(hi, 10000)
    rect = [(5838, 12000), (9250, 9250)] if d4 is None else [(5838, d4), (9250, 12000)]
    alpha = (hi * hi - 2 + 2 * t) / (hi * hi - lo * lo)

    def mix(x, y, k):
        return Q(x, 2**k) * alpha + Q(y, 2**k) * (1 - alpha)

    require(min(row["c"]) >= -(2**39), "force sign")
    c = mix(*row["c"], 40)
    h = [Q(x, 2**40) for x in row["h"]]
    minorant(h)
    L, C = linear_cost(h, [mix(x, y, 80) for x, y in zip(*row["q"], strict=True)], row["lmax"])
    w = 1 / hi
    B = base(h, N - 2) - C - U + (1 + c * (1 + t)) * (3 * w / 2 - w**3 * (1 - t))
    P = r**3 * s**3 * (B + (N - 2) * sum(L)) + (N - 2) * (
        r * r * s * s * (r + s) + c * ((b - t * a) * s**3 + (a - t * b) * r**3)
    )
    return [
        positive(P, [(Q(x, 10000), 2), (Q(y, 10000), 2), (1 - hi**2 / 2, 1 - lo**2 / 2)])
        for x, y in rect
    ]


def verify_hops():
    data = json.loads(Path(__file__).with_name("hops.json").read_text())
    for key, prev, start, end, d4 in [
        ("four", 12000, 13300, 15000, None),
        ("five", 15000, 16000, 17500, 14900),
    ]:
        require(prev**2 + 5838**2 >= start**2, "initial hop bound")
        n = 0
        for row in data[key]:
            n += sum(linear_band(row, start, d4))
            start = row["hi"]
        require(start == end, "incomplete graph distance interval")
        print(f"graph distance at least {key} implies chord > {end}/10000 ({n} rectangles)")
