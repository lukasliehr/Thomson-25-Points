"""Planar covering test for the closest shifted chart."""

import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from arcglobal.nearest import WINDOW, A, base, dot, images, require, small, window
from softplus.proof import U


def peak(v):
    return max(a.upper() for a in v)


def low(v):
    return min(a.lower() for a in v)


def magnitude(v):
    return sum(a.abs_upper() ** 2 for a in v).sqrt().upper()


def distance(x, y):
    return magnitude([a - b for a, b in zip(x, y)])


@lru_cache(maxsize=4)
def allcuts(l):
    raw = images(l)
    out = list(raw)
    for i, (n, r, c) in enumerate(raw):
        for m, t, d in raw[:i]:
            u = [a + b for a, b in zip(n, m)]
            q = magnitude(u)
            if A(".1") < q < A("1.82"):
                out.append(
                    (
                        [x / q for x in u],
                        [(a + b) / q for a, b in zip(r, t)],
                        (c + d) / q,
                    )
                )
    return out


def assemble(l, data):
    r0 = small(l) / A("1.00001")
    k = window(l)
    cuts = allcuts(l)
    raw = images(l)
    weights = base(l)[1][2:]
    mu = low(weights)
    mupper = peak(weights).sqrt().upper()
    restrictions = []
    roots = []
    tests = []
    require(r0 > A(".20") and mu > 0)
    for n, r, c in cuts:
        q = magnitude([a / b.sqrt() for a, b in zip(n, weights)])
        require(q > 0)
        restrictions.append((r, c, q))
    for ix, (params, vals) in enumerate(data):
        x, y, R, beta, eta, hm, _scale = [A(v) / 1000 for v in params[:7]]
        j, v = params[7:9]
        E, g, ds, hs, _, z = vals
        require(0 < R < 1)
        if params[0] == params[1] == 0:
            require(params[2] >= WINDOW[l] and eta > 0 and not v)
            require(params[5] == 0 or params[5] in [q[0] for q in roots])
            credit = E - U - A("1e-9") if l else A(0)
            require(credit >= 0)
            roots.append((params[3], beta, 2 * credit / eta))
            continue
        s = z.entries()[2:]
        w = [x, y]
        cost = E - U - A("1e-9")
        grad = [A(".8") * a for a in g]
        if j >= 0:
            n, r, b = raw[j]
            coeff = A(".8") * v / 1000
            cost += coeff * (dot(n, s) + dot(r, w) - b)
            grad = [a + coeff * b for a, b in zip(grad, r)]
        offsets = [dot(n, s).lower() for n, r, b in cuts]
        tests.append(
            (
                ix,
                w,
                s,
                ds,
                hs,
                R * R,
                hm if params[5] else None,
                cost,
                grad,
                (beta - eta) / 2,
                eta,
                offsets,
            )
        )
    require(len(roots) > 0)
    matrix = [[distance(s[2], t[2]) for s in tests] for t in tests]
    return k * k, r0 * r0, mu, mupper, restrictions, roots, tests, matrix


def inspect(cfg, x0, x1, y0, y1, n, active, detail=False):
    K2, r02, mu, mupper, limits, roots, tests, dist = cfg
    qlo = A(max(x0, -x1, 0) ** 2 + max(y0, -y1, 0) ** 2) / (n * n)
    if qlo > K2:
        return "outside"
    qhi = A(max(x0 * x0, x1 * x1) + max(y0 * y0, y1 * y1)) / (n * n)
    h2 = min((b * qhi - c).upper() for i, b, c in roots)
    s2 = min((K2 - qlo).upper(), (h2 / mu).upper())
    if s2 < 0 or s2 + qhi < r02:
        return "cone"
    S = s2.sqrt().upper()
    H = h2.sqrt().upper()
    low0 = max(A(0), (r02 - qhi).lower()).sqrt().lower()
    x0, x1, y0, y1 = [A(t) / n for t in (x0, x1, y0, y1)]
    rect = [x0.union(x1), y0.union(y1)]
    offsets = []
    minS = low0
    minH = A(0)
    for u, b, d in limits:
        f = (dot(u, rect) - b).lower()
        if f > S or f > d * H:
            return "nearest"
        if f > 0:
            minH = max(minH, (f / d).lower())
            minS = max(minS, f)
        offsets.append(f)
    used = {}
    old = set()
    for _ in range(5):
        anynew = False
        for t, (i, w, s, ds, hs, r2, hm, cut, g, b, eta, shift) in enumerate(tests):
            if t in old or (hm is not None and not H + hs < hm):
                continue
            R = (S + ds).upper()
            for p, d in used.items():
                R = min(R, (dist[t][p] + d).upper())
            if not R * R < r2:
                continue
            a0 = x0 - w[0]
            a1 = x1 - w[0]
            c0 = y0 - w[1]
            c1 = y1 - w[1]
            d2 = (
                max(a0.abs_upper(), a1.abs_upper()) ** 2
                + max(c0.abs_upper(), c1.abs_upper()) ** 2
            )
            if not (R * R + d2 < r2):
                continue
            old.add(t)
            q = (
                cut
                + min((a0 * (g[0] - b * a0)).lower(), (a1 * (g[0] - b * a1)).lower())
                + min((c0 * (g[1] - b * c0)).lower(), (c1 * (g[1] - b * c1)).lower())
            )
            if q > 0:
                active.add(i)
                return "energy"
            if eta > 0:
                r = max(A(0), (-2 * q / eta).upper()).sqrt().upper()
                if minS - ds > r or any(f + d > r for f, d in zip(offsets, shift)):
                    active.add(i)
                    return "shift"
                for p, d in used.items():
                    if dist[t][p] > r + d:
                        # dist is an upper bound. Recompute a lower bound before rejecting.
                        val = sum(
                            (a - c).abs_lower() ** 2 for a, c in zip(s, tests[p][2])
                        )
                        if val > (r + d) * (r + d):
                            active.add(i)
                            return "apart"
                if r < R:
                    used[t] = r
                    anynew = True
                    active.add(i)
                    S = min(S, (r + ds).upper())
                    H = min(H, (mupper * r + hs).upper())
                    if S < minS or H < minH:
                        return "posterior"
        if not anynew:
            break
    if detail:
        return float(S), float(H), float(minS)
    return None


def cover(l, data, cap=29):
    cfg = assemble(l, data)
    w = 10 * WINDOW[l]
    active = set()
    left = []
    cnt = Counter()

    def visit(x0, x1, y0, y1, n, depth):
        if left:
            return
        args = (x0, x1, y0, y1, n, active)
        result = inspect(cfg, *args)
        if result:
            cnt[result] += 1
            return
        if depth == cap:
            left.append(
                (
                    (x0 + x1) / (2 * n),
                    (y0 + y1) / (2 * n),
                    inspect(cfg, *args, detail=True),
                )
            )
            return
        if x1 - x0 > y1 - y0:
            visit(2 * x0, x0 + x1, 2 * y0, 2 * y1, 2 * n, depth + 1)
            visit(x0 + x1, 2 * x1, 2 * y0, 2 * y1, 2 * n, depth + 1)
        else:
            visit(2 * x0, 2 * x1, 2 * y0, y0 + y1, 2 * n, depth + 1)
            visit(2 * x0, 2 * x1, y0 + y1, 2 * y1, 2 * n, depth + 1)

    visit(-1, w, -w, w, 10000, 0)
    return cnt, active, left
