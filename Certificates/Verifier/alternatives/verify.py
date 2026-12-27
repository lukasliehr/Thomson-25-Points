"""Rigorous saddle identification and energy exclusion around four references."""

import sys
from pathlib import Path
from itertools import combinations

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "local"))
from check import N, S, V, I, frac, dot, sub, derivatives, positive, require

HERE = Path(__file__).resolve().parent


def references(label):
    uv = [
        tuple(map(int, line.split()))
        for line in (HERE / f"trial_{label}.txt").read_text().splitlines()
    ]
    require(len(uv) == N)
    m = 10**12
    p = []
    t = []
    for a, b in uv:
        h = m * m + a * a + b * b

        def row(*args):
            return [frac(x, h) for x in args]

        p.append(row(2 * m * m - h, 2 * a * m, 2 * b * m))
        t.extend(
            [
                row(-2 * a * m, h - 2 * a * a, -2 * a * b),
                row(-2 * b * m, -2 * a * b, h - 2 * b * b),
            ]
        )
    return p, t


def inertia(A):
    B = [r.copy() for r in A]
    n = len(B)
    neg = 0
    for k in range(n):
        require(B[k][k].lo > 0 or B[k][k].hi < 0)
        if B[k][k].hi < 0:
            neg += 1
            inv = -(-B[k][k]).inv()
        else:
            inv = B[k][k].inv()
        for i in range(k + 1, n):
            c = B[i][k] * inv
            for j in range(k + 1, i + 1):
                B[i][j] -= c * B[j][k]
    return neg


def verify(label, digits, radius_milli, index):
    p, t = references(label)
    E, g, H = derivatives(p, t, 667)
    require(dot(g, g).hi * 10**18 < S)
    for sign in (-1, 1):
        m = [r.copy() for r in H]
        for j in range(50):
            m[j][j] += frac(sign, 100)
        require(inertia(m) == index)
    G = [[dot(a, b) for a in zip(*p)] for b in zip(*p)]
    positive([[G[i][j] - 8 * int(i == j) for i in range(3)] for j in range(3)])
    positive([[16 * int(i == j) - G[i][j] for i in range(3)] for j in range(3)])
    require(E.lo * 10**10 > (digits + 0) * S + 10**10 * (S // 10**11))
    require(E.hi * 10**10 < (digits + 1) * S - 10**10 * (S // 10**11))
    rho = frac(radius_milli, 1000)
    mx = frac(1415, 1000)
    B = [I(0) for _ in V]
    Lap = [[I(0) for _ in V] for __ in V]
    for i, j in combinations(V, 2):
        u = sub(p[i], p[j])
        r = dot(u, u).sqrt()
        delta = mx * rho
        require(2 * delta.hi < r.lo)
        s = r - delta
        v = (r * s).inv()
        w = v * v
        for a, b in [(i, j), (j, i)]:
            B[a] += v
            Lap[a][a] += w
            Lap[a][b] -= w
    bound = next(k for k in range(15, 100) if all(v.hi < k * S for v in B))
    for k in range(22, 120, 2):
        try:
            positive([[k * int(i == j) - Lap[i][j] for i in V] for j in V])
        except ArithmeticError:
            continue
        break
    else:
        raise ArithmeticError("Laplacian bound")
    gap = (
        E
        - frac(2438127603, 10**7)
        - rho * frac(1, 2 * 10**9)
        - mx * rho * rho * rho * frac(4 * k + bound, 8)
    )
    print(
        label,
        "negative eigenvalues",
        index,
        "energy floor / 1e10",
        digits,
        "radius / 1000",
        radius_milli,
        "Laplacian",
        k,
        "row",
        bound,
        "exclusion margin / 1e9",
        gap.lo * 10**9 // S,
        flush=True,
    )
    require(gap.lo > 0)


if __name__ == "__main__":
    for row in [
        (9050, 2438128669742, 15, 1),
        (429, 2438137028039, 31, 1),
        (6066, 2438153710149, 42, 2),
        (443, 2438418124616, 82, 1),
    ]:
        verify(*row)
