"""A planar interval cover and certified changes of orientation."""

import sys
from functools import lru_cache
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from chartplus.box import MATCH
from chartplus.check import BALL
from softplus.proof import (
    A,
    Mat,
    U,
    base,
    centers,
    cross,
    dot,
    eye,
    numeric,
    positive,
    require,
)

PERMS = {
    0: ["dkcaemlsjibgfnutxrhpovyqw"],
    1: ["nvumefowytlkdagpqxsjcbhri"],
    429: ["yusqxwvltjrhponmdkcibgfea"],
    6066: ["ijcbhrstkdafgqyxulmenopwv", "kdcjtlmeabirsuvwnfghqyxpo"],
}
CUTOFF = {0: 2333, 1: 2333, 429: 2205, 6066: 2382}
WINDOW = {0: 235, 1: 235, 429: 222, 6066: 240}


def norm(v):
    return sum(x.abs_upper() ** 2 for x in v).sqrt().upper()


def unit(v):
    q = dot(v, v).sqrt()
    require(q > 0)
    return [x / q for x in v]


def rotation(P, Q):
    # Right-multiply P to approximately align it to Q.
    u, _, v = np.linalg.svd(numeric(P).T @ numeric(Q))
    r = u @ v
    a, b = [[A(round(float(x) * 10**12)) / 10**12 for x in col] for col in r.T[:2]]
    a = unit(a)
    b = unit([x - y * dot(a, b) for x, y in zip(b, a)])
    c = cross(a, b)
    if np.linalg.det(r) < 0:
        c = [-x for x in c]
    return Mat([a, b, c]).transpose()


@lru_cache(maxsize=4)
def permutations(label):
    return [
        [ord(c) - 97 for c in m] for m in ["abcdefghijklmnopqrstuvwxy", *PERMS[label]]
    ]


def symmetries(label):
    P, T, *_ = centers.read(label)
    M = Mat(P)
    V = base(label)[0]
    positive(eye(3) * A("8.4") - M.transpose() * M)
    F = Mat(
        [
            [
                V[2 * i, 0] * T[2 * i][a] + V[2 * i + 1, 0] * T[2 * i + 1][a]
                for a in range(3)
            ]
            for i in range(25)
        ]
    )
    total = Mat(25, 3)
    for k, perm in enumerate(permutations(label)):
        require(sorted(perm) == list(range(25)))
        R = Mat([P[i] for i in perm])
        Q = rotation(R, M) if k else eye(3)
        require(norm((R * Q - M).entries()) < A("1e-8"))
        F0 = F * Q.transpose()
        images = F0.tolist()
        total += Mat([images[perm.index(j)] for j in range(25)])
    require(norm(total.entries()) < A("1e-7"))
    d = A(CUTOFF[label]) / 10000
    q = d / (1 - d * d / 4).sqrt()
    require(q + A("2e-6") < A(WINDOW[label]) / 1000 < A(".29"))
    require((25 - A("8.4")) / 2 - 5 * A(".3") / A("1.95") > 7)


@lru_cache(maxsize=4)
def references(label):
    # The other centers need not be stationary. These are geometric comparisons only.
    P, T, *_ = centers.read(label)
    V = base(label)[0]
    out = []
    for k in PERMS:
        if k == label:
            continue
        X = centers.read(k)[0]
        if list(PERMS).index(k) < list(PERMS).index(label):
            rad = A(CUTOFF[k]) / 10000
        else:
            rad = A(BALL[k]) / 1000
        match = [MATCH[k].index(c) for c in MATCH[label]]
        require(sorted(match) == list(range(25)))
        for perm in permutations(label):
            Y = Mat([X[match[i]] for i in perm])
            Y = (Y * rotation(Y, Mat(P))).tolist()
            tau = []
            for i, y in enumerate(Y):
                c = 1 + dot(P[i], y)
                require(c > 0)
                tau.extend(2 * dot(T[j], y) / c for j in [2 * i, 2 * i + 1])
            t = Mat([[v] for v in tau])
            z = V.transpose() * t
            error = norm((V * z - t).entries())
            if error < rad:
                w = z.entries()
                out.append((w[:2], norm(w[2:]), ((rad - error) / A("1.00001")) ** 2, k))
    return out


def prep(label, records):
    # First ensure that the use of earlier weighted cones in tail estimates is valid.
    slopes = []
    known = []
    stations = []
    window = WINDOW[label]
    ball = A(BALL[label]) / 1000 / A("1.00001")
    weights = base(label)[1]
    least = min(weights[2:]).lower()
    require(least > 0 and ball > A(".12"))
    for idx, (row, vals) in enumerate(records):
        x, y, k, b, eta, _m1, _m2, _p, _w, rho, hm, _sc = [A(t) / 1000 for t in row]
        E, g, s, h = vals[:4]
        require(0 < k < 1)
        if row[9]:
            require(row[2] >= window and (row[10] == 0 or row[10] in known))
            if label == 0:
                require(norm(g) < A("1e-18"))
                credit = A(0)
            else:
                credit = E - U - A("1e-9")
                require(credit > 0)
            slopes.append((rho, 2 * credit / eta))
            known.append(row[9])
        else:
            cut = E - U - A("1e-9")
            stations.append(
                (
                    idx,
                    [x, y],
                    k * k,
                    hm if row[10] else None,
                    s,
                    h,
                    eta,
                    (b - eta) / 2,
                    cut,
                    [A(".8") * v for v in g],
                )
            )
    require(slopes)
    return ball * ball, least, slopes, stations, references(label)


def gap2(ends, w):
    dx0 = ends[0] - w[0]
    dx1 = ends[1] - w[0]
    dy0 = ends[2] - w[1]
    dy1 = ends[3] - w[1]
    return (
        max(dx0.abs_upper(), dx1.abs_upper()) ** 2
        + max(dy0.abs_upper(), dy1.abs_upper()) ** 2
    )


def inspect(label, cfg, low, high, n, active, detail=False):
    ball2, least, slopes, stations, other = cfg
    lo2 = sum(max(0, x, -y) ** 2 for x, y in zip(low, high))
    hi2 = sum(max(x * x, y * y) for x, y in zip(low, high))
    win = WINDOW[label]
    if lo2 * 10**6 > win * win * n * n:
        return "outside"
    upper = A(hi2) / (n * n)
    lower = A(lo2) / (n * n)
    H = min((m * upper - q).upper() for m, q in slopes)
    S = min((A(win * win) / 10**6 - lower).upper(), (H / least).upper())
    if S < 0 or S + upper < ball2:
        return "cone"
    S = S.sqrt().upper()
    H = H.sqrt().upper()
    smin = max(A(0), (ball2 - upper).lower()).sqrt().lower()
    ends = [A(y) / n for pair in zip(low, high) for y in pair]
    tested = set()
    for _ in range(5):
        old = S
        for w, ds, r2, k in other:
            gap = gap2(ends, w)
            if (S + ds) ** 2 + gap < r2:
                return f"reference {k}"
        for i, w, r2, hm, ds, dh, eta, b, cut, g in stations:
            if i in tested or (hm is not None and not H + dh < hm):
                continue
            if not (S + ds) ** 2 < r2:
                continue
            if not gap2(ends, w) + (S + ds) ** 2 < r2:
                continue
            tested.add(i)
            f = cut
            for j in [0, 1]:
                d0 = ends[2 * j] - w[j]
                d1 = ends[2 * j + 1] - w[j]
                f += min((d0 * (g[j] - b * d0)).lower(), (d1 * (g[j] - b * d1)).lower())
            if f + eta * max(A(0), (smin - ds).lower()) ** 2 / 2 > 0:
                active.add(i)
                return "station"
            if eta > 0:
                radius = max(A(0), (-2 * f / eta).upper()).sqrt()
                new = (ds + radius).upper()
                if new < S:
                    S = new
                    active.add(i)
        if not S < old:
            break
    if detail:
        return float(S), float(H), float(smin)
    return None


def cover(label, records, cap=18, limit=1):
    from collections import Counter

    cfg = prep(label, records)
    counts = Counter()
    active = set()
    unresolved = []

    def visit(low, high, n, depth):
        if len(unresolved) >= limit:
            return
        answer = inspect(label, cfg, low, high, n, active)
        if answer:
            counts[answer] += 1
            return
        if depth >= cap:
            xyz = inspect(label, cfg, low, high, n, active, True)
            unresolved.append(([(x + y) / (2 * n) for x, y in zip(low, high)], xyz))
            return
        i = 1 if (high[1] - low[1]) > (high[0] - low[0]) else 0
        a, b = [2 * x for x in low], [2 * x for x in high]
        p, q = a.copy(), b.copy()
        p[i] = q[i] = low[i] + high[i]
        visit(a, q, 2 * n, depth + 1)
        visit(p, b, 2 * n, depth + 1)

    w = 10 * WINDOW[label]
    visit([-1, -w], [w, w], 10000, 0)
    return counts, active, unresolved
