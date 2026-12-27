"""Interval verification of short-edge restrictions."""

from pathlib import Path
from functools import lru_cache
from itertools import product, combinations_with_replacement
from flint import fmpq as Q, fmpq_poly, arb, ctx
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from stronger.verify import positive, legendre, psd, require

ctx.prec = 96
MIN, MAX, D = Q(5838, 10000), Q(1175, 1000), Q(925, 1000)
U = Q(2438127603, 10000000)
# Classes R,L,Y,X and pair coefficient order.
CLASSES = (
    (0, 0),
    (0, 1),
    (0, 2),
    (0, 3),
    (1, 1),
    (1, 2),
    (2, 2),
    (1, 3),
    (2, 3),
    (3, 3),
)
TYPES = [
    ((4, 7, 7), (3, 1, 1), 1),
    ((5, 8, 7), (3, 1, 2), 1),
    ((6, 8, 8), (3, 2, 2), 1),
    ((4, 1, 1), (0, 1, 1), -1),
    ((5, 2, 1), (0, 1, 2), -1),
    ((6, 2, 2), (0, 2, 2), -1),
    ((0, 0, 0), (0, 0, 0), 0),
    ((0, 1, 1), (1, 0, 0), 0),
    ((0, 2, 2), (2, 0, 0), 0),
]
KNOTS = [Q(73 + 5 * i, 100) for i in range(10)]
SCALE = 10**11
PI = arb.pi()


def degree_bound(raw):
    T = raw["T"]
    C = raw["C"]
    g = raw["vertex"]
    worst = (float("inf"),)
    for d in range(4, 9):
        r = 24 - d
        l = d - 2
        for a in range(2):
            for p in (8, 16):
                for q in (4 * l, 8 * l):
                    nc = [
                        r * (r - 1) // 2 - 69 - d + p + q,
                        r * l - q + 3 * l,
                        2 * r - p + 6,
                        r,
                        l * (l - 1) // 2 - d + 4 - a,
                        2 * l - 4 + 2 * a,
                        1 - a,
                    ]
                    fc = [d - 4 + a, 4 - 2 * a, a] * 2 + [
                        46 + 2 * d - p - q,
                        q - 4 * l,
                        p - 8,
                    ]
                    total = (
                        sum(n * c for n, c in zip(nc, C))
                        + sum(n * c for n, c in zip(fc, T))
                        + sum(n * c for n, c in zip((r, l, 2, 1), g))
                    )
                    require(sum(nc) == 231 and sum(fc) == 46)
                    worst = min(worst, (total, d, a, p, q))
    return Q(worst[0], SCALE)


PAIRS = tuple(combinations_with_replacement(range(3), 2))
FACES = tuple(t for t in combinations_with_replacement(range(3), 3) if t != (2, 2, 2))
CUT_TYPES = [
    (tuple(PAIRS.index(tuple(sorted((t[i - 2], t[i - 1])))) for i in range(3)), t, 0)
    for t in FACES
]


def cases(a):
    b = 23 - a
    for c in (0, 1):
        h = 2 - c
        for r, s in product(range(5), repeat=2):
            if r + s > 4:
                continue
            if h + r < 2 or h + s < 3:
                continue
            if a >= 4 and h + r < 3:
                continue
            if a >= 8 and h + r < 4:
                continue
            if a >= 5 and h + s < 4:
                continue
            t = r + s + h
            for i, j, w in product(range(17), range(17), range(2 * c + 1)):
                E = [
                    3 * (a - 1) - r - i,
                    t,
                    i + h + w,
                    3 * (b - 1) - s - j,
                    j + h + 2 * c - w,
                    c,
                ]
                nc = [
                    p - e
                    for p, e in zip(
                        [a * (a - 1) // 2, a * b, 2 * a, b * (b - 1) // 2, 2 * b, 1], E
                    )
                ]
                fc = [
                    2 * (a - 1) - r - i,
                    r,
                    i,
                    s,
                    2 * h,
                    w,
                    2 * (b - 1) - s - j,
                    j,
                    2 * c - w,
                ]
                if min(E + nc + fc) < 0:
                    continue
                require(sum(nc) == 231 and sum(fc) == 46)
                if E[0] < a - 1 or E[3] < b - 1 or E[2] < 2 or E[4] < 2:
                    continue
                if a >= 3 and E[0] > 3 * a - 6:
                    continue
                if not 8 <= E[2] + E[4] + 2 * c <= 16:
                    continue
                if (
                    not 4 * a <= 2 * E[0] + t + E[2] <= 8 * a
                    or not 4 * b <= 2 * E[3] + t + E[4] <= 8 * b
                ):
                    continue
                if 2 * E[0] + E[2] < 3 * a or 2 * E[3] + E[4] < 3 * b:
                    continue
                yield nc, fc, (a, b, 2)


def cut_bound(raw, low, high):
    worst = None
    qty = 0
    for a in range(low, high + 1):
        for nc, fc, degs in cases(a):
            total = (
                sum(n * c for n, c in zip(nc, raw["C"]))
                + sum(n * c for n, c in zip(fc, raw["T"]))
                + sum(n * c for n, c in zip(degs, raw["vertex"]))
            )
            qty += 1
            worst = total if worst is None else min(worst, total)
    require(worst is not None)
    print("sizes", low, "through", high, "verified count tuples", qty, flush=True)
    return Q(worst, SCALE)


def count_bound(raw):
    m = raw["m"]
    require(type(m) == int and m == 4)
    p = raw["price"]
    require(type(p) == int)
    n = 25 - m
    c = raw["C"]
    g = raw["vertex"]
    total = (
        n * g[0]
        + m * g[1]
        + n * (n - 1) // 2 * c[0]
        + n * m * c[1]
        + m * (m - 1) // 2 * c[2]
        + 46 * raw["T"][0]
        + 6 * m * p
    )
    extra = raw["extra"]
    require(
        len(extra) == 5
        and all(type(x) == int for x in extra)
        and extra[0] <= 0
        and extra[2] <= 0
    )
    total += 4 * extra[0] + extra[2]
    return Q(total, SCALE)


DIAMOND = [
    ((0, 0, 0), (0, 0, 0), 0),
    ((0, 1, 1), (1, 0, 0), 0),
    ((0, 2, 2), (2, 0, 0), 0),
    ((4, 2, 1), (0, 1, 2), -1),
    ((5, 4, 4), (1, 2, 2), 1),
]


def diamond_bound(raw, mode):
    worst = None
    for p, q in product((8, 16), (8, 16)):
        nc = (136 + p + q, 46 - p, 48 - q, 1)
        fc = (54 - p - q, p - 6, q - 8, 4, 2)
        total = (
            sum(n * c for n, c in zip(nc, raw["C"]))
            + sum(n * c for n, c in zip(fc, raw["T"]))
            + sum(n * c for n, c in zip((21, 2, 2), raw["vertex"]))
            + 12 * sum(raw["price"])
        )
        for r in range(5):
            if mode == "short" and r == 4 or mode == "outer" and r != 4:
                continue
            for k in range(max(0, r - 2), r // 2 + 1):
                trial = total + 2 * r * raw["extra"][0] + k * raw["extra"][1]
                worst = trial if worst is None else min(worst, trial)
    require(worst is not None)
    print(mode, float(Q(worst, SCALE)), flush=True)
    return Q(worst, SCALE)


RING_PAIRS = (
    (0, 0),
    (0, 1),
    (0, 2),
    (0, 3),
    (1, 1),
    (2, 2),
    (1, 2),
    (1, 3),
    (2, 3),
    (3, 3),
)
RING_COLORS = [
    (0, 0, 0),
    (0, 0, 1),
    (0, 0, 2),
    (0, 0, 3),
    (0, 1, 1),
    (0, 1, 2),
    (0, 1, 3),
    (1, 1, 3),
    (1, 2, 3),
    (2, 3, 3),
]
RING_TYPES = [
    (
        tuple(RING_PAIRS.index(tuple(sorted((t[i - 2], t[i - 1])))) for i in range(3)),
        t,
        0,
    )
    for t in RING_COLORS
]
TRANSFERS = {
    (9, 8): 1,
    (8, 8): -1,
    (8, 6): 1,
    (8, 7): 1,
    (5, 6): -1,
    (6, 7): -1,
    (7, 7): -1,
    (7, 4): 1,
    (4, 4): -1,
}


def ring_bound(raw):
    worst = None
    for p, r, s in product((10, 16), (16, 32), range(3)):
        for q in (12 - s, 16 - 3 * s):
            nc = (54 - s + p + q + r, 76 - r + 2 * s, 42 - p, 44 - q, 6 - s, 1, 4, 4)
            fc = (
                66 + s - p - q - r,
                r - 12 - 2 * s,
                p - 10,
                q - 12 + s,
                s,
                4,
                4 - 2 * s,
                s,
                4,
                2,
            )
            require(sum(nc) == 231 and sum(fc) == 46)
            total = (
                sum(n * c for n, c in zip(nc, raw["C"]))
                + sum(n * c for n, c in zip(fc, raw["T"]))
                + sum(n * c for n, c in zip((17, 4, 2, 2), raw["vertex"]))
                + 12 * sum(raw["price"])
            )
            worst = total if worst is None else min(worst, total)
    require(worst is not None)
    return Q(worst, SCALE)


def verify(raw, lo=0, hi=0, count=False, diamond=None):
    star = not lo and not count and not diamond
    ring = diamond == "outer"
    nn = 2 if count else 4 if (star or ring) else 3
    if count:
        classes = tuple(combinations_with_replacement(range(2), 2))
        types = [
            (
                tuple(
                    classes.index(tuple(sorted((t[i - 2], t[i - 1])))) for i in range(3)
                ),
                t,
                0,
            )
            for t in combinations_with_replacement(range(2), 3)
        ]
        nk = ns = 3
    elif ring:
        classes = RING_PAIRS
        types = RING_TYPES
        nk = 8
        ns = 10
    elif diamond:
        require(diamond in ("long", "short", "outer"))
        classes = PAIRS
        types = DIAMOND
        nk = 4
        ns = 6
    else:
        classes = CLASSES if star else PAIRS
        types = TYPES if star else CUT_TYPES
        nk = 7 if star else 6
        ns = 9 if star else 6

    def v(k):
        def scaled(x):
            if isinstance(x, list):
                return [scaled(y) for y in x]
            require(type(x) == int)
            return Q(x, SCALE)

        return scaled(raw[k])

    h, lam, mark, wt, tr, cn, cv, ft = [
        v(k) for k in ("h", "angles", "mark", "knots", "transfer", "C", "vertex", "T")
    ]
    require(len(h) == len(classes) and all(len(z) == 13 for z in h))
    require(len(lam) == len(mark) == len(cv) == nn)
    require(all(len(y) == 2 and y[0] >= 0 >= y[1] for y in mark))
    require(len(wt) == ns and all(len(y) == 9 and min(y) >= 0 for y in wt))
    require(
        len(tr) == (3 if star else 5 if ring else 1 if diamond else 0)
        and all(len(y) == 3 for y in tr)
    )
    require(len(cn) == nk and len(ft) == (1 if count else len(types)))

    if diamond:
        rate = [Q(0)] * (nn - 2) + v("price")
        require(len(rate) == nn)
        if not ring:
            extra = v("extra")
            require(len(extra) == 2)

    def idx(i, j):
        return classes.index((min(i, j), max(i, j)))

    for weights in zip(*h):
        psd([[weights[idx(i, j)] for i in range(nn)] for j in range(nn)])
    for i in range(nn):
        require(cv[i] < 2 * PI * lam[i] - sum(h[idx(i, i)]) / 2)
    H = [legendre(y) for y in h]
    X = fmpq_poly([0, 1])
    for j, val in enumerate(cn):
        positive(1 - X * (H[j] + val), D, 2)
    J = [-1 - X * X * P.derivative() for P in H]
    ends = sorted(set([MIN, MAX, D] + [a for a in KNOTS if MIN < a < MAX]))
    blocks = list(zip(ends, ends[1:]))

    @lru_cache(None)
    def side(seg, id, sign):
        a, b = seg
        m = (a + b) / 2
        r = (b - a) / 2
        y = arb(m, r)
        z = arb(m)
        p = 0
        dp = 0
        w = [0] + wt[id]
        for i, (l, u) in enumerate(zip(KNOTS, KNOTS[1:])):
            if l <= m <= u:
                dp = (w[i + 1] - w[i]) / (u - l)
                p = w[i] + dp * (m - l)
        t = J[id](fmpq_poly([m, r]))
        gp = arb(t[0], sum(abs(c) for c in t.coeffs()[1:])) / (2 * y * y)
        g = arb((1 / m - H[id](m)) / 2)
        if count:
            g -= arb(cn[id]) / 2
            if id == 2:
                g -= arb(Q(raw["extra"][0], SCALE)) / 2
            if b <= D:
                g -= arb(Q(raw["price"], SCALE)) * id
        if diamond and b <= D:
            g -= arb(sum(rate[col] for col in classes[id]))
        if sign:
            u, v, s = [arb(x) * sign for x in tr[id - 4]]
            g -= (z - 0.75) * (u + (z - 0.75) * (v + (z - 0.75) * s))
            gp -= u + (y - 0.75) * (2 * v + 3 * (y - 0.75) * s)
        return y, z, arb(0, r), g, gp, arb(p), arb(p, abs(dp) * r), arb(dp)

    @lru_cache(120000)
    def geo(box):
        x, m = zip(*((v[0], v[1]) for v in [side(seg, 0, 0) for seg in box]))
        A, B, C = (v * v for v in x)
        a, b, c = m
        d, e, f = (v * v for v in m)

        def det(q):
            g0 = 4 * d * e - (d + e - f) ** 2 - q * d * e * f
            v = (
                g0
                + (A - d) * (2 * (B + C - A) - q * B * C)
                + (B - e) * (2 * (C + A - B) - q * C * A)
                + (C - f) * (2 * (A + B - C) - q * A * B)
            )
            return g0, v

        r0, dom = det(1 / arb(".607") ** 2)
        if dom < 0:
            return False
        _, disc = det(1)
        if not disc > 0:
            return None
        R = disc.sqrt()
        result = []
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            a, b, c = m[i], m[j], m[k]
            q = (b * b + c * c - a * a) / (2 * b * c)
            s = (2 * q / (4 - a * a).sqrt()).asin()
            a, b, c = x[i], x[j], x[k]
            d, e, f = a * a, b * b, c * c
            qr = (e + f - d) / (2 * b * c)
            result.append(
                (
                    q,
                    s,
                    qr,
                    a / (b * c),
                    (d + e - f) / (2 * d * c),
                    (d + f - e) / (2 * d * b),
                    a * (e + f - d) / ((4 - d) * R),
                    (d + e - f) / (a * R),
                    (d + f - e) / (a * R),
                )
            )
        return r0, result

    def visit(box, depth):
        if any(box[i][0] > box[j][1] for i, j in order):
            return 0
        require(depth < 82)
        mat = geo(box)
        if mat is False:
            return 0
        if mat is not None:
            r0, feat = mat
            _, _, dx, g, gp, p, P, pp = zip(
                *(side(s, j, v) for s, j, v in zip(box, edge, sg))
            )
            z = sum(g)
            for i in range(3):
                z -= p[i] * feat[i][0] + L[i] * feat[i][1]
                aa, bb = QQ[i]
                ang = feat[i - 1][1] + feat[i - 2][1]
                z -= (aa * (ang - PI * 2 / 5)).max(bb * (ang - PI / 3))
            if z < threshold and r0 >= 0:
                raise ArithmeticError((typ, z, threshold, box))
            budget = []
            for i in range(3):
                j, k = (i + 1) % 3, (i + 2) % 3
                _, _, q, u, v, y, d0, d1, d2 = feat[i]
                grad = gp[i] - pp[i] * q + P[i] * u - P[j] * v - P[k] * y
                grad -= L[i] * d0 + (L[j] - L[i]) * d1 + (L[k] - L[i]) * d2
                grad -= M[i] * (d1 + d2) + M[j] * (d0 - d1) + M[k] * (d0 - d2)
                budget.append(dx[i] * grad)
            if z + sum(budget) > threshold:
                return 1
            axis = max(range(3), key=lambda j: float(budget[j].rad()))
        else:
            axis = max(range(3), key=lambda j: box[j][1] - box[j][0])
        a, b = box[axis]
        m = (a + b) / 2
        return sum(
            visit(box[:axis] + (q,) + box[axis + 1 :], depth + 1)
            for q in ((a, m), (m, b))
        )

    total = 0
    for typ, (edge, color, sign) in enumerate(types):
        order = [
            (i, j) for i in range(3) for j in range(i + 1, 3) if edge[i] == edge[j]
        ]
        require(all(edge[i] == idx(color[i - 2], color[i - 1]) for i in range(3)))
        sg = (
            [TRANSFERS.get((typ, e), 0) for e in edge]
            if ring
            else [sign if e == 4 else 0 for e in edge]
            if diamond
            else [sign, 0, 0]
        )
        L = [arb(lam[color[i - 2]] + lam[color[i - 1]]) for i in range(3)]
        QQ = [tuple(map(arb, mark[j])) for j in color]
        M = [u.union(v) for u, v in QQ]
        threshold = ft[0 if count else typ]
        if count and typ == 3:
            threshold += Q(raw["extra"][2], SCALE)

        def allowed(j, b):
            if count:
                return True
            if ring:
                if j == 9:
                    return b[1] <= D
                if j == 8:
                    return b[0] >= D
                return True
            if diamond:
                if j == 5:
                    return b[0] >= D if diamond == "long" else b[1] <= D
                if j == 4 and diamond == "outer":
                    return b[0] >= D
                return True
            return (j != (7 if star else 1) or b[0] >= D) and (
                not star or j != 8 or b[1] <= D
            )

        intervals = [[b for b in blocks if allowed(j, b)] for j in edge]
        accepted = 0
        for box in product(*intervals):
            if diamond and not ring and typ == 4:
                r = sum(e == 4 and seg[0] >= D for e, seg in zip(edge, box))
                threshold = ft[typ] + 2 * r * extra[0] + (r == 2) * extra[1]
            accepted += visit(box, 0)
        total += accepted

    lower = (
        ring_bound(raw)
        if ring
        else diamond_bound(raw, diamond)
        if diamond
        else count_bound(raw)
        if count
        else degree_bound(raw)
        if star
        else cut_bound(raw, lo, hi)
    )
    print(
        diamond or ("degree count" if count else "star" if star else "cut"),
        total,
        "triangle boxes, lower bound",
        str(lower),
        flush=True,
    )
    geo.cache_clear()
    side.cache_clear()
    require(lower > U)
    return lower


def run():
    for name, lo, hi in [("star", 0, 0), ("small", 2, 5), ("large", 6, 11)]:
        raw = json.loads(Path(__file__).with_name(name + ".json").read_text())
        verify(raw, lo, hi)
    print("The graph of chords shorter than .925 is three-connected.")
    verify(json.loads(Path(__file__).with_name("cluster.json").read_text()), count=True)
    for name in ("long", "short", "outer"):
        verify(
            json.loads(Path(__file__).with_name(name + ".json").read_text()),
            diamond=name,
        )
    print("At most three vertices have short degree three.")


if __name__ == "__main__":
    run()
