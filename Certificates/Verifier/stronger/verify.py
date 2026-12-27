"""Rigorous verification of reusable Delaunay face costs."""

from pathlib import Path
from functools import lru_cache
from itertools import product, combinations_with_replacement
from flint import fmpq as Q, fmpq_poly, arb, ctx
import json
import sys
from flint import arb_poly

ctx.prec = 96
lo, non, hi = Q(5838, 10000), Q(925, 1000), Q(1175, 1000)


def require(x):
    if not x:
        raise ArithmeticError("degree cut failed")


def legendre(coefficients):
    """Sum coefficients[l-1] P_l(1-r^2/2)."""
    t = fmpq_poly([1, 0, Q(-1, 2)])
    p, q = fmpq_poly([1]), t
    y = fmpq_poly()
    for l, c in enumerate(coefficients, 1):
        y += c * q
        p, q = q, ((2 * l + 1) * t * q - l * p) / (l + 1)
    return y


def positive(p, a, b, depth=0):
    t = p(fmpq_poly([(a + b) / 2, (b - a) / 2]))
    if t[0] > sum(abs(x) for x in t.coeffs()[1:]):
        return
    require(depth < 40)
    positive(p, a, (a + b) / 2, depth + 1)
    positive(p, (a + b) / 2, b, depth + 1)


def psd(A):
    while A:
        d = A[0][0]
        require(d >= 0)
        if not d:
            require(not any(A[0]))
            A = [row[1:] for row in A[1:]]
        else:
            A = [
                [row[j] - A[0][j] * row[0] / d for j in range(1, len(A))]
                for row in A[1:]
            ]


def verify(file):
    raw = json.loads(Path(file).read_text())

    def read(n, scale=11):
        def val(x):
            if type(x) == list:
                return [val(v) for v in x]
            require(type(x) == int)
            return Q(x, 10**scale)

        return val(raw[n])

    extended = "transfer" in raw
    labels = 3 if extended else 5
    E = list(combinations_with_replacement(range(labels), 2))
    if extended:
        T = list(combinations_with_replacement(range(labels * labels), 3))
        transfer = read("transfer")
        require(len(transfer) == len(E) and all(len(y) == 3 for y in transfer))
    else:
        T = [
            t
            for t in combinations_with_replacement(range(labels), 3)
            if t[:2] != (0, 0)
        ]
    h = read("h")
    ang = read("angle")
    w = read("knots")
    C, D, F = (read(k, 10) for k in ("C", "D", "T"))
    require(
        len(h) == len(w) == len(C) == len(E)
        and len(F) == len(T)
        and len(ang) == len(D) == labels
    )
    require(
        all(len(y) == len(h[0]) for y in h)
        and all(len(y) == 6 and min(y) >= 0 for y in w)
    )
    ids = {
        (a, b): E.index(tuple(sorted((a, b))))
        for a, b in product(range(labels), repeat=2)
    }
    for r in zip(*h):
        psd([[r[ids[i, j]] for i in range(labels)] for j in range(labels)])
    for i in range(labels):
        require(D[i] < 2 * arb.pi() * ang[i] - sum(h[ids[i, i]]) / 2)
    H = [legendre(y) for y in h]
    x = fmpq_poly([0, 1])
    for j, v in enumerate(H):
        positive(1 - x * (v + C[j]), non, 2)
    # Reparameterize by height and Euclidean angles.
    rad = arb.pi() / 180
    require(2 * (1 - arb(".795") ** 2).sqrt() * (28 * rad).sin() < lo)
    require(1 - lo**2 / 3 < Q(945, 1000) ** 2)

    @lru_cache(None)
    def height(n, i):
        dh = arb(".075") / n
        h = arb(".795") + (2 * i + 1) * dh
        H = h + arb(0, dh.upper())
        D = 2 * (1 - H * H).sqrt()
        return h, H, dh, 2 * (1 - h * h).sqrt(), D, -4 * H / D

    @lru_cache(None)
    def angle(n, i):
        dt = 48 * rad / n
        t = 28 * rad + (2 * i + 1) * dt
        T = t + arb(0, dt.upper())
        s, c = t.sin_cos()
        S, C = T.sin_cos()
        return s, c, dt, S, C

    @lru_cache(120000)
    def geom(n, i, j):
        h, H, dh, d, D, dD = height(n, i)
        s, c, dt, S, C = angle(n, j)
        r = d * s
        R = D * S
        if R < lo or R > hi:
            return None
        phi = (c / (h * s)).atan()
        l = 1 - (1 - H * H) * S * S
        return r, R, phi, c, S, C, dD * S, D * C, C * S / l, H / l, dh, dt

    centers = [Q(k, 100) for k in range(55, 126, 10)]

    def prepare(H, c):
        p = H(fmpq_poly([c, 1]))
        return arb(c), arb_poly(p), arb_poly(p.derivative())

    poly = [[prepare(a, c) for c in centers] for a in H]
    zero = arb(0)
    knots = [Q(78 + 8 * i, 100) for i in range(-1, 7)]
    slopes = []
    sums = []
    for z, (u, v) in enumerate(E):
        y = [0] + w[z] + [0]
        slopes.append(
            [
                (arb(a), arb(b), arb(p), arb((q - p) / (b - a)))
                for a, b, p, q in zip(knots, knots[1:], y, y[1:])
            ]
        )
        sums.append(arb(ang[u] + ang[v]))

    def spline(id, r, R):
        d = zero if R < knots[0] or R > knots[-1] else None
        u = zero if R < knots[0] or R > knots[-1] else None
        p = None if r >= knots[0] and r <= knots[-1] else zero
        if not (R >= knots[0] and R <= knots[-1]):
            d = u = zero
        for a, b, c, m in slopes[id]:
            if R < a or R > b:
                continue
            x = c + (R - a) * m
            d = m if d is None else d.union(m)
            u = x if u is None else u.union(x)
            if not (r < a or r > b):
                value = c + (r - a) * m
                p = value if p is None else p.union(value)
        require(p is not None and d is not None and u is not None)
        return p, u, d

    def down(t):
        return int((t * 10**10).lower().floor().unique_fmpz())

    @lru_cache(400000)
    def part(n, i, j, id, sign):
        g = geom(n, i, j)
        if g is None:
            return None
        r, R, phi, c, S, Cs, rh, rt, ph, pt, dh, dt = g
        # The floating point conversion only selects a Taylor center.
        a, f, df = poly[id][max(0, min(7, int(float(r) * 10) - 5))]
        v = (1 / r - f(r - a) - C[id]) / 2
        der = (-1 / (R * R) - df(R - a)) / 2
        if sign:
            u, t, b = transfer[abs(sign) - 1]
            sg = 1 if sign > 0 else -1
            q, Qx = r - 0.75, R - 0.75
            v -= sg * q * (u + q * (t + q * b))
            der -= sg * (u + Qx * (2 * t + Qx * 3 * b))
        w, W, dw = spline(id, r, R)
        lam = sums[id]
        val = v - w * c - lam * phi
        radial = der - dw * Cs
        dtgrad = (radial * rt + W * S + lam * pt) * dt
        dhgrad = (radial * rh + lam * ph) * dh
        return down(val - dtgrad), down(val + dtgrad), down(-dhgrad), down(dhgrad)

    def visit(n, i, j, k, l):
        angles = (j, k, l)
        if any(angles[a] > angles[b] for a, b in order):
            return 0
        A = part(n, i, j, edge[0], sign[0])
        B = part(n, i, k, edge[1], sign[1])
        D = part(n, i, l, edge[2], sign[2])
        if A is None or B is None or D is None:
            return 0
        # Within the three angle intervals the normalized offsets sum to 1 or 2.
        # The affine lower bound is minimized at a vertex of this simplex.
        delta = n - j - k - l
        require(delta in (1, 2))
        low = (
            A[0] + B[0] + D[0] + min(A[1] - A[0], B[1] - B[0], D[1] - D[0])
            if delta == 1
            else A[1] + B[1] + D[1] + min(A[0] - A[1], B[0] - B[1], D[0] - D[1])
        )
        low += min(A[2] + B[2] + D[2], A[3] + B[3] + D[3])
        if low > raw["T"][typ]:
            return 1
        if n >= 131072:
            raise ArithmeticError((typ, n, i, j, k, l, low, raw["T"][typ]))
        return sum(
            visit(2 * n, 2 * i + a, 2 * j + b, 2 * k + c, 2 * l + d)
            for b, c, d in kids[delta]
            for a in (0, 1)
        )

    kids = {
        d: [p for p in product((0, 1), repeat=3) if 2 * d - sum(p) in (1, 2)]
        for d in (1, 2)
    }
    total = 0
    n = 16
    for typ, t in enumerate(T):
        order = [(i, j) for i in range(3) for j in range(i + 1, 3) if t[i] == t[j]]
        v = [u // labels for u in t] if extended else t
        opp = [u % labels for u in t] if extended else t
        edge = [ids[v[i - 2], v[i - 1]] for i in range(3)]
        sign = [((a > b) - (a < b)) * (ids[a, b] + 1) for a, b in zip(v, opp)]
        count = sum(
            visit(n, i, j, k, n - j - k - d)
            for i in range(n)
            for j in range(n)
            for k in range(n - j)
            for d in (1, 2)
            if n - j - k - d >= 0
        )
        total += count
    part.cache_clear()
    geom.cache_clear()
    height.cache_clear()
    angle.cache_clear()
    print("Verified", Path(file).name, "with", total, "triangle boxes", flush=True)
    return raw


if __name__ == "__main__":
    for name in sys.argv[1:] or [
        Path(__file__).with_name(s) for s in ("psd.json", "third.json")
    ]:
        verify(name)
