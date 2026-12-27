"""Certify a local degree condition and a cut condition for the .925 graph."""

from functools import lru_cache
from itertools import product
from pathlib import Path
import sys, json
from flint import fmpq as Q, fmpq_poly, arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "marked"))
from density import legendre, positive

ctx.prec = 96
MIN, MAX, D = Q(5838, 10000), Q(1175, 1000), Q(925, 1000)


def require(cond):
    if not cond:
        raise ArithmeticError("short graph test failed")


def verify(name):
    star = name == "star"
    combined = name == "joint"
    cut = name in ("cut", "joint")
    pair = not (star or cut)
    adjacent = name in ["short", "long"]
    path = Path(__file__).with_name(name + ".json")
    data = json.loads(Path(path).read_text())
    require(len(data) == 38 + int(pair) and all(type(x) == int for x in data))
    x = [Q(t, 10**11) for t in data]
    h = x[:13]
    c, F, price, lam = x[13:17]
    w = x[17:37]
    nu = Q(0) if combined else x[37]
    joint = x[38] if pair else Q(0)
    require(min(h + w) >= 0)
    if not cut:
        require(price <= 0)
    else:
        require(price > 0 and nu == 0)
    H = legendre(h)
    X = fmpq_poly([0, 1])
    positive(1 - X * (H + c), D, 2)
    J = -1 - X * X * H.derivative()
    margin = (
        231 * c - Q(25, 2) * sum(h) + 46 * F + 2 * arb.pi() * lam - Q(2438127603, 10**7)
    )
    if star:
        margin += price + 2 * arb.pi() * nu
    elif combined:
        margin += 7 * price
    elif cut:
        margin += Q(47, 10) * price
    else:
        margin += (
            price * (2 if name == "short" else 4)
            + 4 * arb.pi() * nu
            + (2 * joint if adjacent else 0)
        )
    require(margin > 0)
    knots = [Q(t, 100) for t in range(70, 121, 5)]
    ends = sorted(set([MIN, MAX, D] + [a for a in knots if MIN < a < MAX]))
    blocks = list(zip(ends, ends[1:]))

    @lru_cache(None)
    def side(seg, id):
        a, b = seg
        m = (a + b) / 2
        r = (b - a) / 2
        y = arb(m, r)
        z = arb(m)
        p = 0
        dp = 0
        wt = [0] + w[id * 10 : id * 10 + 10]
        for i, (l, u) in enumerate(zip(knots, knots[1:])):
            if l <= m <= u:
                dp = (wt[i + 1] - wt[i]) / (u - l)
                p = wt[i] + dp * (m - l)
        t = J(fmpq_poly([m, r]))
        gp = arb(t[0], sum(abs(c) for c in t.coeffs()[1:])) / (2 * y * y)
        g = arb((1 / m - H(m)) / 2)
        return y, z, arb(0, r), g, gp, arb(p), arb(p, abs(dp) * r), arb(dp)

    @lru_cache(120000)
    def geo(box):
        x, m = zip(*((v[0], v[1]) for v in [side(seg, 0) for seg in box]))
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
            _, _, dx, g, gp, p, P, pp = zip(*(side(s, j) for s, j in zip(box, edge)))
            z = sum(g)
            for i in range(3):
                z -= p[i] * feat[i][0] + L[i] * feat[i][1]
            if z < threshold and r0 >= 0:
                raise ArithmeticError((edge, box, z, threshold))
            budget = []
            for i in range(3):
                j, k = (i + 1) % 3, (i + 2) % 3
                _, _, q, u, v, y, d0, d1, d2 = feat[i]
                grad = gp[i] - pp[i] * q + P[i] * u - P[j] * v - P[k] * y
                grad -= L[i] * d0 + (L[j] - L[i]) * d1 + (L[k] - L[i]) * d2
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
    cases = [(0, 0, 0), (0, 1, 1)]
    if cut:
        cases.extend([(0, 0, 1), (1, 1, 1)])
    if adjacent:
        cases.append((0, 1, 1))
    for ix, edge in enumerate(cases):
        double = adjacent and ix == 2
        order = [
            (i, j) for i in range(3) for j in range(i + 1, 3) if edge[i] == edge[j]
        ]
        L = [arb(lam + (nu * (2 - t if double else t))) for t in edge]
        for box in product(blocks, repeat=3):
            if cut and any(box[i][0] < D and edge[i] for i in range(3)):
                continue
            if double and name == "short" and box[0][0] >= D:
                continue
            if double and name == "long" and box[0][0] < D:
                continue
            extra = (
                price * [0, 0, 1, Q(27, 10)][sum(edge)]
                if cut
                else price * sum(t and seg[1] <= D for t, seg in zip(edge, box)) / 2
            )
            if combined and sum(edge) == 1:
                extra = price / 4
            threshold = F + extra + (joint if double else 0) - arb.pi() * lam / 2
            total += visit(box, 0)
    print(path.name, "energy surplus", margin, "terminal boxes", total, flush=True)


if __name__ == "__main__":
    for name in ["star", "cut", "short", "long", "none", "joint"]:
        verify(name)
