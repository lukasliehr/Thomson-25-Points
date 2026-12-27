"""Incidence proof for the minimum and the closest saddle in this package."""

from verify import references
from check import HERE as LOCAL, V, S, I, frac, read_center, dot, sub, cross, require
from itertools import combinations


def check_branch():
    P, _, _ = read_center()
    X, _ = references(9050)
    sigma = list(V)
    for i, j in [
        (2, 6),
        (3, 5),
        (7, 8),
        (9, 15),
        (10, 14),
        (11, 13),
        (16, 18),
        (19, 22),
        (20, 21),
        (23, 24),
    ]:
        sigma[i] = j
        sigma[j] = i
    v = sub(X[20], X[21])

    def reflect(x):
        a = 2 * dot(v, x) * dot(v, v).inv()
        return [r - a * y for r, y in zip(x, v)]

    delta = [sub(reflect(x), X[sigma[i]]) for i, x in enumerate(X)]
    require(sum(dot(x, x) for x in delta).hi * 10**18 < S)

    # Both true orbits have representatives within this coordinate tolerance.
    def near(p):
        return [[a + I(-S // 10**6, S // 10**6) for a in x] for x in p]

    X = near(X)
    P = near(P)
    require(dot(X[0], X[1]).absmax() * 100 < 99 * S)
    cand = [
        [
            22,
            5,
            4,
            18,
            9,
            3,
            1,
            10,
            21,
            8,
            6,
            23,
            0,
            17,
            19,
            2,
            7,
            14,
            12,
            15,
            20,
            16,
            24,
            13,
            11,
        ],
        [
            24,
            12,
            4,
            7,
            8,
            0,
            10,
            1,
            21,
            9,
            11,
            16,
            3,
            17,
            15,
            2,
            18,
            20,
            5,
            19,
            14,
            23,
            22,
            13,
            6,
        ],
    ]
    sad = [
        [
            15,
            16,
            7,
            6,
            5,
            14,
            22,
            23,
            17,
            8,
            1,
            0,
            4,
            13,
            21,
            24,
            19,
            18,
            9,
            2,
            3,
            12,
            20,
            11,
            10,
        ],
        [
            15,
            16,
            22,
            14,
            5,
            6,
            7,
            17,
            23,
            24,
            21,
            13,
            4,
            0,
            1,
            8,
            9,
            18,
            19,
            20,
            12,
            3,
            2,
            10,
            11,
        ],
    ]
    table = dict(
        line.split()
        for line in (LOCAL.parent / "graphs/fullerenes.txt").read_text().splitlines()
    )
    rows = [{ord(v) - 97 for v in ns} for ns in table["430"].split(",")]
    edges = {tuple(sorted((i, j))) for i in V for j in rows[i]}
    require(
        len(rows) == 25
        and len(edges) == 69
        and all(i in rows[j] and j in rows[i] for i, j in edges)
    )
    col = [len(row) for row in rows]
    for _ in range(4):
        b = [(col[i], tuple(sorted(col[j] for j in rows[i]))) for i in V]
        col = [sorted(set(b)).index(t) for t in b]
    require(len(set(col)) == 25)
    for name, p, ms, exception, quad, e55 in [
        ("minimum", P, cand, (22, 23), {0, 11, 21, 22}, 15),
        ("saddle", X, sad, (3, 11), {20, 21, 23, 24}, 14),
    ]:
        tri = []
        for i, j, k in combinations(V, 3):
            if {i, j, k} <= quad:
                continue
            u = cross(sub(p[j], p[i]), sub(p[k], p[i]))
            D = [dot(u, sub(p[i], p[l])) for l in V if l not in (i, j, k)]
            if all(x.lo > 0 for x in D) or all(x.hi < 0 for x in D):
                tri.append((i, j, k))
        require(len(tri) == 44)
        i, j, k, _ = sorted(quad)
        u = cross(sub(p[j], p[i]), sub(p[k], p[i]))
        Sides = [dot(u, sub(p[i], p[l])) for l in V if l not in quad]
        require(all(x.lo > 0 for x in Sides) or all(x.hi < 0 for x in Sides))
        E = {e for f in tri for e in combinations(f, 2)}
        require(len(E) == 68)
        D = set(combinations(sorted(quad), 2)) - E
        require(len(D) == 2 and len(set().union(*D)) == 4)
        deg = [sum(i in a for a in E) for i in V]
        require(sum(deg[i] == deg[j] == 5 for i, j in E) == e55)
        exc = set()
        for perm in ms:
            require(sorted(perm) == list(V))

            def pair(i, j):
                return tuple(sorted((perm[i], perm[j])))

            (d,) = [e for e in D if pair(*e) == exception]
            require({pair(*e) for e in E} | {exception} == edges)
            exc.add(d)
            for i, j in combinations(V, 2):
                r = (2 - 2 * dot(p[i], p[j])).sqrt()
                if (i, j) in E:
                    require(1000 * r.hi < 919 * S)
                else:
                    require(1000 * r.lo > 990 * S)
                if pair(i, j) == (22, 23):
                    lo, hi = (1003, 1004) if name == "minimum" else (918, 919)
                    require(lo * S < 1000 * r.lo <= 1000 * r.hi < hi * S)
                if pair(i, j) == (3, 11):
                    lo, hi = (910, 912) if name == "minimum" else (993, 994)
                    require(lo * S < 1000 * r.lo and 1000 * r.hi < hi * S)
        require(exc == D)
        print(name, "graph 430; exceptional edge", exception, "5-5 edges", e55)


if __name__ == "__main__":
    check_branch()
