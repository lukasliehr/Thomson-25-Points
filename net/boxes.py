"""Partial matching tests in the 39 measured chord lengths."""

from pathlib import Path
import sys, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from net.triangles import (
    plans,
    guard,
    choices,
    read_cases,
    reconstruct,
    edge,
    require,
    eye,
    A,
)
from completion.check import data, compile_test
from anchors.balls import Mat, dot, centers
from center.omitbox import magnitude, minus
from kernel import cross, positive, numeric
import numpy as np
from itertools import combinations_with_replacement, product

NATIVE = {0: 60, 1: 60, 429: 59, 6066: 1320}
RADIUS = A(".049")
WIDTH = A(".00065")


def reference(label):
    src = centers.read(label)[0]
    i = NATIVE[label]
    v = read_cases(False)[1][i]
    return [src[v.index(j)] for j in range(25)]


def rotation(P, i, j, k):
    a = P[i]
    v = P[j]
    b = [y - dot(a, v) * x for x, y in zip(a, v)]
    b = [x / dot(b, b).sqrt() for x in b]
    c = cross(a, b)
    if dot(c, P[k]) < 0:
        c = [-x for x in c]
    require(dot(c, P[k]) > 0, "seed")
    return [[dot(x, y) for y in (a, b, c)] for x in P]


def certify(plan, label):
    k, matching, moves, keys, signs, ids = plan
    keep = sorted(set(range(25)) - set(p for a, p in matching))
    P = rotation(reference(label), *moves[0])
    pairs = {e: (2 - 2 * dot(P[e[0]], P[e[1]])).sqrt() for e in keys}
    if any(v - WIDTH > A("1.168") for v in pairs.values()):
        return None
    for (a, b, c), sgn in zip(moves, signs):
        require(sgn * dot(P[a], cross(P[b], P[c])) > A(".2"), "correct side")
        h = [pairs[edge(i, j)] for i, j in [(a, b), (b, c), (a, c)]]
        for x in h:
            require(A(".64") + WIDTH < x < A("1.168") - WIDTH, "side")
        require(2 * (max(x.upper() for x in h) + WIDTH) + WIDTH < sum(h), "triangle")
    rec = reconstruct(plan, pairs)
    require(
        magnitude([v for j in keep for v in minus(rec[j], P[j])]) < A("1e-12"), "frame"
    )
    # Three equations per vertex, with three equations in total for fixing rotation.
    L = Mat(63, 63)
    B = Mat(39, 21)
    for h, (a, b) in enumerate(keys):
        i, j = keep.index(a), keep.index(b)
        for t in range(3):
            L[h, 3 * i + t] = P[a][t] - P[b][t]
            L[h, 3 * j + t] = -L[h, 3 * i + t]
        B[h, i] = B[h, j] = 1
    for i, a in enumerate(keep):
        x, y, z = P[a]
        for t, r in enumerate(P[a]):
            L[39 + i, 3 * i + t] = r
        for t, row in enumerate(((0, -z, y), (z, 0, -x), (-y, x, 0))):
            for m, u in enumerate(row):
                L[60 + t, 3 * i + m] = u
    D = L.inv().tolist()
    V = Mat([r[:39] for r in D])
    M = (Mat([r[39:60] for r in D]) + V * B) * A(".5")
    # Bound the quadratic remainder on the rank-one inputs xx^T.
    cv = Mat([list(m) + [-x / 2 for x in v] for m, v in zip(M.tolist(), V.tolist())])
    Q = (cv.transpose() * cv).tolist()
    idx = {(i, i): i for i in range(21)}
    for j, (a, b) in enumerate(keys):
        i, k = keep.index(a), keep.index(b)
        idx[i, k] = idx[k, i] = 21 + j
    pairs2 = list(combinations_with_replacement(range(21), 2))
    root2 = A(2).sqrt()
    scale = [A(1) if i == j else root2 for i, j in pairs2]
    mat = Mat(231, 231)
    for r, (a, b) in enumerate(pairs2):
        for t, (c, d) in enumerate(pairs2[: r + 1]):
            z = A(0)
            for i, j in [(c, d), (d, c)]:
                if (a, i) in idx and (b, j) in idx:
                    z += Q[idx[a, i]][idx[b, j]]
            mat[r, t] = mat[t, r] = z * scale[r] * scale[t] / 2
    kappa = A(int(np.sqrt(np.linalg.eigvalsh(numeric(mat))[-1]) * 1000) + 2) / 1000
    positive(eye(231) * kappa**2 - mat)
    # A numerical diagonal domination proposal followed by a verified residual.
    W = V.transpose() * V
    y = [pairs[e] + WIDTH / 2 for e in keys]
    W = Mat([[W[i, j] * y[i] * y[j] for j in range(39)] for i in range(39)])
    H = numeric(W)
    U = np.random.default_rng(42).standard_normal((39, 6))
    for _ in range(400):
        Z = H @ U
        U = Z / np.linalg.norm(Z, axis=1, keepdims=True)
    D = np.sum(U * (H @ U), axis=1)
    D += max(0.0, -np.linalg.eigvalsh(np.diag(D) - H)[0]) + 0.00001
    weights = [A(float(x)) for x in D]
    for j, x in enumerate(weights):
        require(x > 0)
        W[j, j] -= x
    positive(-W)
    g = sum(weights).sqrt()
    require(WIDTH * g + kappa * RADIUS**2 < RADIUS, ("barrier", float(g)))
    return g


def run(jobs):
    guard()
    for x, y, z in product([1 - A(".64") ** 2 / 2, 1 - A("1.168") ** 2 / 2], repeat=3):
        require(
            1 - x * x - y * y - z * z + 2 * x * y * z > A(".036"),
            "triangle determinant",
        )
    table = plans()
    frame = read_cases(False)[1]
    cases = []
    results = []
    for label, i in NATIVE.items():
        for k, ax in enumerate(choices(8)):
            M = [frame[i].index(p) for a, p in ax]
            cases.append(data(label, M, 490))
        for plan in table:
            y = certify(plan, label)
            if y is not None:
                results.append(y)
    require(len(cases) == 32 and len(results) == 68, "all references")
    print(
        "Local length boxes",
        len(results),
        "maximum linear bound",
        max(float(v) for v in results),
    )
    with TemporaryDirectory() as d:
        path = Path(d) / "cover"
        compile_test(path)

        def one(inp):
            p = subprocess.run(
                [path], text=True, input=inp, capture_output=True, check=True
            )
            return int(p.stdout.splitlines()[-1].split()[4])

        with ThreadPoolExecutor(jobs) as pool:
            counts = list(pool.map(one, cases))
    print(
        len(counts),
        "unlabelled completions verified in",
        sum(counts),
        "rectangle visits",
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=3)
    jobs = p.parse_args().jobs
    require(1 <= jobs <= 16, "jobs")
    run(jobs)
