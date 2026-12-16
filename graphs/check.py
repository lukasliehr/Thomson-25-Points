"""Interval verification of a graph inequality. Requires python-flint."""

from flint import arb, arb_poly, ctx
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys, json

ctx.prec = 96
pi, zero = arb.pi(), arb(0)
N = 25


def require(ok):
    if not ok:
        raise ArithmeticError("verification failed")


def graph(text):
    adj = [[ord(x) - 97 for x in t] for t in text.split(",")]
    require(len(adj) == N)
    faces = []
    for i, nb in enumerate(adj):
        require(len(nb) == len(set(nb)) and i not in nb)
        for j, k in zip(nb, nb[1:] + nb[:1]):
            require(0 <= j < N and i in adj[j] and adj[j][adj[j].index(i) - 1] == k)
            if i < min(j, k):
                faces.append((i, j, k))
    edges = [(i, j) for i, j in combinations(range(N), 2) if i in adj[j]]
    require(len(edges) == 69 and len(faces) == 46)
    return edges, faces


def legendre(n):
    t = arb_poly([1, 0, -0.5])
    P = [arb_poly([1]), t]
    for k in range(1, n):
        P.append(((2 * k + 1) * t * P[k] - k * P[k - 1]) * (arb(1) / (k + 1)))
    return P[1:]


# q(d) - 1/d evaluated at the centre, and its derivative on centre+[-h,h].
def segment(q, m, h):
    u = arb(0, h)
    p = q(arb_poly([m, 1]))
    return p[0] - 1 / m, p.derivative()(u) + 1 / ((m + u) * (m + u))


def nonedge(q, eps, minimum):
    best = arb(-100)

    def visit(a, b, n):
        nonlocal best
        m = (a + b) / 2
        h = (b - a) / 2
        y, g = segment(q, m, h)
        best = best.max(y.upper()).upper()
        t = (y + g * arb(0, h)).upper()
        if t < best + eps:
            return
        require(n < 30)
        visit(a, m, n + 1)
        visit(m, b, n + 1)

    visit(minimum, arb(2), 0)
    return best + eps


R = arb(".607")


# d = 0.58+0.634*u. Node j at depth k corresponds to u in [j,j+1]/2^k.
@lru_cache(None)
def axis(k, j):
    h = arb(".317") / (1 << k)
    m = arb(".58") + (2 * j + 1) * h
    u = arb(0, h)
    d = m + u
    return m, h, u, d, m * m, d * d, d * d - m * m


@lru_cache(150000)
def geometry(k, J):
    v = [axis(k, j) for j in J]
    a, b, c = [x[4] for x in v]
    A, B, C = [x[5] for x in v]
    delta = [x[-1] for x in v]

    def det(f):
        p = 2 * (a * b + b * c + c * a) - a * a - b * b - c * c - f * a * b * c
        t = (
            p
            + delta[0] * (2 * (B + C - A) - f * B * C)
            + delta[1] * (2 * (C + A - B) - f * C * A)
            + delta[2] * (2 * (A + B - C) - f * A * B)
        )
        return p, t

    center, test = det(1 / (R * R))
    if test < 0:
        return False
    d, D = det(1)
    if not D > 0:
        return None
    s = []
    g = []
    for i in range(3):
        a, b, c = [v[(i + j) % 3][4] for j in range(3)]
        A, B, C = [v[(i + j) % 3][5] for j in range(3)]
        x = v[i][3]
        s.append(((b + c - a) / (b * c * (4 - a)).sqrt()).asin())
        z = 1 / D.sqrt()
        # Partial derivatives in column i, with g0 = sum of all three.
        g0 = z * x * (B + C - A) / (4 - A)
        g1 = z * (A + B - C) / x
        g2 = z * (A + C - B) / x
        g.append((g0, g1, g2))
    t = []
    for i in range(3):
        p = s[i]
        for j in range(3):
            g0, g1, g2 = g[j]
            p += v[j][2] * [g0 - g1 - g2, g1, g2][(i - j) % 3]
        t.append(p)
    return s, t, g, center


def face_bound(poly, lam, params, sign, eps, incidences=(2, 2, 2)):
    best = arb(-100)
    calls = 0

    @lru_cache(None)
    def edge(i, k, j):
        m, h, u, d, *_ = axis(k, j)
        q, g = segment(poly[i], m, h)
        a, b, c, p, r = params[i]
        mu = lambda x: (
            a + 5 * b * (x - arb(".83")).max(zero) + 5 * c * (x - 1).max(zero)
        )
        df = lambda w: zero if d < w else arb(1) if d > w else arb(0.5, 0.5)
        mp = 5 * b * df(arb(".83")) + 5 * c * df(1)
        # sign changes at the other face.
        f = q / incidences[i] + sign[i] * (m - 0.75) * (p + r * (m - 0.75))
        d1 = g / incidences[i] + sign[i] * (p + 2 * r * (d - 0.75))
        offset = lam[(i + 1) % 3] + lam[(i + 2) % 3]
        return f, d1, mu(m) + offset, mu(d) + offset, mp, u

    def visit(k, J):
        nonlocal best, calls
        calls += 1
        require(k < 24)
        geom = geometry(k, J)
        if geom is False:
            return
        if geom is not None:
            s, t, g, c = geom
            e = [edge(i, k, j) for i, j in enumerate(J)]
            val = sum(f + w * z for (f, _, w, _, _, _), z in zip(e, s))
            if c >= 0:
                best = best.max(val.upper()).upper()
            for i, (_, d, _, w, p, u) in enumerate(e):
                g0, g1, g2 = g[i]
                grad = (
                    d
                    + p * t[i]
                    + w * g0
                    + (e[(i + 1) % 3][3] - w) * g1
                    + (e[(i + 2) % 3][3] - w) * g2
                )
                val += u * grad
            if val < best + eps:
                return
        for child in product(*[(2 * j, 2 * j + 1) for j in J]):
            visit(k + 1, child)

    # A heuristic starting value can only weaken the resulting bound.
    for j in [1, 2, 3, 4]:
        visit(4, (j, j, j))
    visit(0, (0, 0, 0))
    return best + eps, calls


def lower_bounds(edges, marked):
    # For graph distance >= k, squared chord >= .925^2+(k-2)*.581^2.
    if not marked:
        return {(i, j): arb(".82") for i, j in combinations(range(N), 2)}
    dist = [[0 if i == j else N for j in range(N)] for i in range(N)]
    for i, j in edges:
        dist[i][j] = dist[j][i] = 1
    for k, i, j in product(range(N), repeat=3):
        dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
    return {
        (i, j): (arb(".925") ** 2 + (min(dist[i][j], 4) - 2) * arb(".581") ** 2).sqrt()
        for i, j in combinations(range(N), 2)
        if dist[i][j] > 1
    }


def verify(path, eps=None, verbose=False):
    data = json.loads(Path(path).read_text())
    edges, faces = graph(data["graph"])
    marked = data.get("marked", False)
    limits = lower_bounds(edges, marked)
    if eps is None:
        eps = arb(".0014") if marked else arb(".002")
    Z = data["Z"]
    P = legendre(len(Z))
    D = data["scale"]
    require(isinstance(D, int) and D > 0)
    require(len(data["lam"]) == N and len(data["params"]) == 5)
    require(all(len(row) == 69 for row in data["params"]))
    require(
        all(isinstance(x, int) for row in [data["lam"]] + data["params"] for x in row)
    )
    lam = [arb(a) / D for a in data["lam"]]
    params = {
        e: [arb(y) / D for y in row] for e, row in zip(edges, zip(*data["params"]))
    }
    require(all(v >= 0 for row in params.values() for v in row[:3]))
    for M in Z:
        require(len(M) == N and all(len(r) == len(M[0]) for r in M))
        require(all(isinstance(x, int) for r in M for x in r))
    tr = arb(sum(x * x for M in Z for r in M for x in r)) / (D * D)
    LB = 2 * pi * sum(lam) - tr / 2
    p = {}
    for i, j in combinations(range(N), 2):
        q = sum(
            T * (arb(sum(a * b for a, b in zip(M[i], M[j]))) / (D * D))
            for T, M in zip(P, Z)
        )
        if (i, j) in params:
            p[i, j] = q
        else:
            LB -= nonedge(q, arb(".00001"), limits[i, j])
    if verbose:
        print("after nonedges", LB, flush=True)
    total = 0
    for face in faces:
        opposite = [(face[(i + 1) % 3], face[(i + 2) % 3]) for i in range(3)]
        sign = [1 if a > b else -1 for a, b in opposite]
        ids = [tuple(sorted(e)) for e in opposite]
        u, c = face_bound(
            [p[e] for e in ids],
            [lam[j] for j in face],
            [params[e] for e in ids],
            sign,
            eps,
        )
        total += c
        LB -= u
        if verbose:
            print(face, u, c, geometry.cache_info(), flush=True)
    print(path, "marked", marked, "LB", LB, "boxes", total, flush=True)
    require(LB > arb("243.8127603"))


if __name__ == "__main__":
    paths = sys.argv[1:] or sorted(Path(__file__).parent.glob("cert_*.json"))
    require(paths)
    for path in paths:
        verify(path)
