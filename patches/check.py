"""Interval exclusion of every completion of a specified set of closed stars."""

import sys, json
from pathlib import Path
from itertools import combinations
from flint import arb
from structure import N, require, boundary, wheel, motif

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from graphs.check import face_bound, legendre, nonedge


def verify(path, eps=None):
    data = json.loads(Path(path).read_text())
    stars = {int(k): v for k, v in data["stars"].items()}
    faces, edges, mult, dist = boundary(stars)
    ne = len(edges)
    if eps is None:
        eps = arb(data.get("eps", ".005"))
    require(eps > 0)
    Z = data["Z"]
    P = legendre(len(Z))
    D = data["scale"]
    require(isinstance(D, int) and D > 0)
    require(len(data["lam"]) == N and len(data["params"]) == 5)
    require(all(len(row) == ne for row in data["params"]))
    require(
        all(isinstance(x, int) for row in [data["lam"]] + data["params"] for x in row)
    )
    lam = [arb(a) / D for a in data["lam"]]
    require(all(lam[v] == 0 for v in range(N) if v not in stars))
    params = {
        e: [arb(y) / D for y in row] for e, row in zip(edges, zip(*data["params"]))
    }
    count = dict(zip(edges, mult))
    require(all(v >= 0 for row in params.values() for v in row[:3]))
    require(all(v == 0 for e in edges if count[e] == 1 for v in params[e]))
    for M in Z:
        require(len(M) == N and all(len(r) == len(M[0]) for r in M))
        require(all(isinstance(x, int) for r in M for x in r))
    tr = arb(sum(x * x for M in Z for r in M for x in r)) / (D * D)
    LB = 2 * arb.pi() * sum(lam) - tr / 2
    p = {}
    for i, j in combinations(range(N), 2):
        q = sum(
            T * (arb(sum(a * b for a, b in zip(M[i], M[j]))) / (D * D))
            for T, M in zip(P, Z)
        )
        if (i, j) in params:
            p[i, j] = q
        else:
            d = dist[i][j]
            lower = (
                arb(".581")
                if d < 2
                else (arb(".925") ** 2 + (d - 2) * arb(".581") ** 2).sqrt()
            )
            LB -= nonedge(q, arb(".00001"), lower)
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
            [count[e] for e in ids],
        )
        total += c
        LB -= u
    print(path, "closed stars", len(stars), "LB", LB, "boxes", total, flush=True)
    require(LB > arb("243.8127603"))
    return stars


if __name__ == "__main__":
    paths = sys.argv[1:] or sorted(Path(__file__).parent.glob("cert_*.json"))
    require(paths)
    for path in paths:
        f = verify(path)
        key = Path(path).stem.removeprefix("cert_")
        if key.startswith("w"):
            require(f == wheel(key[1:]))
        if key.isdigit():
            require(f == motif(key))
