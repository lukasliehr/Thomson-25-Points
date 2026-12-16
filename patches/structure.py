"""Partial configurations specified by complete oriented vertex stars.
Unknown vertices carry all labels up to 24 that are not in the stars.
"""

from itertools import combinations, product

N = 25


def require(ok):
    if not ok:
        raise ValueError("bad patch")


def boundary(stars):
    face = set()
    for i, nb in stars.items():
        require(
            0 <= i < N and 4 <= len(nb) <= 8 and len(set(nb)) == len(nb) and i not in nb
        )
        for j, k in zip(nb, nb[1:] + nb[:1]):
            require(0 <= j < N)
            face.add(min((i, j, k), (j, k, i), (k, i, j)))
    incidence = {}
    for i, j, k in face:
        for x, y, z in [(i, j, k), (j, k, i), (k, i, j)]:
            require((x, y) not in incidence)
            incidence[x, y] = z
    edges = sorted(
        (i, j)
        for i, j in combinations(range(N), 2)
        if (i, j) in incidence or (j, i) in incidence
    )
    mult = [int((i, j) in incidence) + int((j, i) in incidence) for i, j in edges]
    # The matrix M overestimates possible adjacencies. Every true edge is in M.
    M = [[0 if i == j else 1 for j in range(N)] for i in range(N)]
    for i, nb in stars.items():
        for j in range(N):
            if j not in nb:
                M[i][j] = M[j][i] = 0
        # A chord of a link gives a separating triangle.
        for j, k in combinations(nb, 2):
            if (j, k) not in incidence or incidence[j, k] != i:
                if (k, j) not in incidence or incidence[k, j] != i:
                    M[j][k] = M[k][j] = 0
    for i, j in edges:
        require(M[i][j] == 1)
    # Each edge with both incident triangles known has no other common neighbour.
    for (i, j), m in zip(edges, mult):
        if m == 2:
            for k in range(N):
                if k not in (i, j, incidence[i, j], incidence[j, i]):
                    if tuple(sorted((i, k))) in edges:
                        M[j][k] = M[k][j] = 0
                    if tuple(sorted((j, k))) in edges:
                        M[i][k] = M[k][i] = 0
    # Shortest paths in a supergraph give safe lower bounds on graph distances.
    dist = [[0 if i == j else 1 if M[i][j] else 4 for j in range(N)] for i in range(N)]
    for k, i, j in product(range(N), repeat=3):
        dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
    return sorted(face), edges, mult, dist


def motif(degs):
    """The unique local pattern of one star, two incident stars or a facial triple."""
    d = list(map(int, degs))
    if len(d) == 1:
        return {0: list(range(1, d[0] + 1))}
    if len(d) == 2:
        return {
            0: [1, 2] + list(range(4, d[0] + 1)) + [3],
            1: [0, 3] + list(range(d[0] + 1, sum(d) - 2)) + [2],
        }
    assert len(d) == 3
    # 3+i lies across the edge opposite i
    k = 6
    stars = {}
    for i, v in enumerate(d):
        j, n = (i + 1) % 3, (i + 2) % 3
        stars[i] = [j, n, 3 + j] + list(range(k, k + v - 4)) + [3 + n]
        k += v - 4
    return stars


def wheel(degs):
    """Hub and one complete corona. Extra identifications are separate cases."""
    d = list(map(int, degs))
    n = len(d)
    f = {0: list(range(1, n + 1))}
    k = n + 1
    outer = [None] * n
    for i, v in enumerate(d):
        if v > 4:
            outer[i] = [k]
            k += 1
    for i, v in enumerate(d):
        if v == 4:
            p = (i - 1) % n
            while outer[p] is None:
                p = (p - 1) % n
            outer[i] = outer[p]
    for i, v in enumerate(d):
        row = [(i + 1) % n + 1, 0, (i - 1) % n + 1] + outer[i - 1]
        if v > 4:
            row += list(range(k, k + v - 5)) + outer[i]
            k += v - 5
        f[i + 1] = row
    return f
