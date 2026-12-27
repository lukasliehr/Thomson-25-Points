"""Gram tubes, two weak functionals and single affine stopping tests."""

import sys
from functools import cache, lru_cache
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from softplus.domain import CUTOFF, MATCH, rotation
from softplus.proof import (
    A,
    Mat,
    U,
    base,
    centers,
    certify,
    dot,
    eye,
    numeric,
    pairs,
    positive,
    require,
)

LABELS = tuple(CUTOFF)
# Stereographic radius, maximum aligned chord distance, all-dot radius and
# allowed norm of the two linear forms. The scale of this table is 10^4.
OUTER = {
    0: (2850, 2820, 8100, 620),
    1: (2850, 2820, 8100, 650),
    429: (2350, 2333, 6710, 880),
    6066: (2600, 2577, 7410, 1410),
}
CONES = {
    0: [
        [285, 65, 80, 255, 800, 430, 6000, 0],
        [285, 65, 80, 255, 800, 430, 5000, 6000],
    ],
    1: [[285, 65, 80, 255, 800, 430, 5000, 0]],
    429: [[235, 65, 80, 255, 800, 430, 4000, 0]],
    6066: [
        [260, 50, 90, 220, 850, 400, 6000, 0],
        [260, 65, 80, 255, 800, 430, 4000, 6000],
    ],
}
NORM = {0: 160, 1: 154, 429: 167, 6066: 159}
WEAK = {0: 81, 1: 84, 429: 101, 6066: 157}


def radius(l):
    return A(CUTOFF[l]) / 10000


def gram2(d):
    return d * d * (A("8.31") - d * d / 2)


def verify_outer(path, label):
    previous = 0
    for R, eta, mu1, mu2, p, w, rho, old in CONES[label]:
        require(R * 10 == OUTER[label][0] and old == previous)
        row = [0, 0, R, 0, eta, mu1, mu2, p, w, rho, old, 300 if old else 0]
        E, g, _s, _h, weights = certify(path, label, row, False)
        previous = rho
    credit = A(0) if not label else E - U - A("1e-9")
    require(credit >= 0)
    if not label:
        require(sum(x * x for x in g) < A("1e-36"))
    least = min(weights[2:])
    lower = (least * (radius(label) / A("1.00001")) ** 2 + 2000 * credit / eta) / (
        least + A(rho) / 1000
    )
    require(lower > (A(WEAK[label]) / 1000) ** 2)
    return len(CONES[label])


@lru_cache(maxsize=4)
def aligned(label):
    src = centers.read(label)[0]
    dest = Mat(centers.read(0)[0])
    x = Mat([src[MATCH[label].index(c)] for c in MATCH[0]])
    return x * rotation(x, dest) if label else dest


@lru_cache(maxsize=4)
def reference(label):
    P, T, *_ = centers.read(label)
    M = Mat(P)
    B = M.transpose() * M
    positive(B - eye(3) * A("8.31"))
    C = M * B.inv()
    V = base(label)[0]
    axes = []
    n2 = A(0)
    for k in (0, 1):
        F = Mat(
            [
                [
                    V[2 * i, k] * T[2 * i][a] + V[2 * i + 1, k] * T[2 * i + 1][a]
                    for a in range(3)
                ]
                for i in range(25)
            ]
        )
        Z = F * C.transpose()
        Z = (Z + Z.transpose() - C * M.transpose() * Z) / 2
        L = (Z + Z.transpose()) / 2
        require(sum(x * x for x in (2 * L * M - F).entries()) < A("1e-18"))
        u = A(float(np.linalg.norm(numeric(L), ord=2))) + A(".00001")
        positive(eye(25) * (u * u) - L * L.transpose())
        n2 += u * u
        axes.append([2 * L[i, j] for i, j in pairs])
    require(n2 < (A(NORM[label]) / 1000) ** 2)
    # Pass to the same matching as the four Gram centers.
    inv = [MATCH[label].index(c) for c in MATCH[0]]
    index = {p: i for i, p in enumerate(pairs)}
    order = [index[tuple(sorted((inv[i], inv[j])))] for i, j in pairs]
    center = [dot(P[inv[i]], P[inv[j]]) for i, j in pairs]
    return center, [[row[k] for k in order] for row in axes]


def entry_tests(label):
    reference(label)
    K, d, q, w = [A(t) / 10000 for t in OUTER[label]]
    require(radius(label) < d and d * d / (1 - d * d / 4) < K * K)
    require(q * q < gram2(d) and 4 * q * q / A("8.31") < 1)
    loss = (
        A(".00001") * K
        + A("1.00001") * K**3 / 4
        + A("1e-9")
        + A(NORM[label]) * K * K / 1000
    )
    require(w + loss < A(WEAK[label]) / 1000)
    print(
        "Gram",
        label,
        "ball radius",
        float(gram2(radius(label)).sqrt()),
        "larger radius",
        OUTER[label][2] / 10000,
    )


def accepts(dots, label):
    """Sufficient condition for a box of unordered Arb dots in the common labels."""
    p, axes = reference(label)
    delta = [dots[e] - u for e, u in zip(pairs, p)]
    r2 = sum(v.abs_upper() ** 2 for v in delta)
    if r2 <= gram2(radius(label)):
        return True
    _, _, q, w = OUTER[label]
    return (
        r2 <= (A(q) / 10000) ** 2
        and sum(dot(a, delta).abs_upper() ** 2 for a in axes) <= (A(w) / 10000) ** 2
    )


# Tetrahedron and all six segment tubes. The first coordinate of each
# certificate is the radius in thousandths, followed by barycentric weights.
GRAM = [
    (250, [0, 4492103, 4511800, 996097]),
    (604, [1, 1, 0, 0]),
    (494, [46695, 0, 53305, 0]),
    (458, [50952, 0, 0, 49048]),
    (259, [0, 48330, 51670, 0]),
    (433, [0, 50876, 0, 49124]),
    (525, [0, 0, 55278, 44722]),
]


def point(l, ambient):
    return aligned(l).entries() if ambient else reference(l)[0]


def tube(radius_milli, weights, ambient=False, full=False):
    selected = [(k, w) for k, w in zip(LABELS, weights) if full or w]
    points = [point(l, ambient) for l, _ in selected]
    d = [radius(l) ** 2 if ambient else gram2(radius(l)) for l, _ in selected]
    w = [A(a) / sum(weights) for _, a in selected]
    center = [dot(w, col) for col in zip(*points)]
    for p, r in zip(points, d):
        dist = sum((x - y) * (x - y) for x, y in zip(p, center))
        require(r - dist > (A(radius_milli) / 1000) ** 2, "tube")
    print(
        "Ambient" if ambient else "Gram",
        "tube",
        [l for l, _ in selected],
        radius_milli,
        "/ 1000",
    )


def mixture_accepts(dots, weights):
    """Use any nonnegative integer weights on labels 0, 1, 429, 6066."""
    require(
        len(weights) == 4
        and all(type(w) is int and w >= 0 for w in weights)
        and sum(weights) > 0
    )
    w = [A(v) / sum(weights) for v in weights]
    P = [point(l, False) for l in LABELS]
    c = [dot(w, col) for col in zip(*P)]
    loss = [sum((x - y) * (x - y) for x, y in zip(p, c)) for p in P]
    budget = dot(w, [gram2(radius(l)) - d for l, d in zip(LABELS, loss)])
    return sum((dots[e] - v).abs_upper() ** 2 for e, v in zip(pairs, c)) <= budget


# Only these supplementary affine tests require the global inertia bound.
# Thresholds and ambient radii are in ten-thousandths.
AFFINE = {
    (0,): (505, 2240),
    (1,): (505, 2240),
    (429,): (450, 2120),
    (6066,): (535, 2310),
    (0, 1): (406, 1000),
    (0, 429): (264, 145),
    (429, 6066): (305, 360),
}


@cache
def price(labels=(0, 1)):
    """Return a constant and 300 univariate coefficients in the common labels."""
    bound, R = [A(v) / 10000 for v in AFFINE[labels]]
    P = [aligned(k) for k in labels]
    M = sum(P, Mat(25, 3)) / len(P)
    B = M.transpose() * M
    positive(B - eye(3) * A("8.15"))
    trace = sum(B[i, i] for i in range(3))
    m = sum(x * x for x in (B - eye(3) * (trace / 3)).entries()).abs_upper().sqrt()
    var = 25 - trace
    err = max(var.abs_upper(), (var - bound).abs_upper())
    floor = (A(25) / 3 - A(".194") - bound).sqrt() + A("8.15").sqrt()
    cost = bound + ((A(".274") + m + A(".817") * bound) ** 2 + err**2 / 3) / floor**2
    require(
        cost + var < sum(radius(l) ** 2 for l in labels) / len(labels), "polar price"
    )
    J = eye(25) - M * B.inv() * M.transpose()
    for X in P:
        d = sum(v * v for v in (J * X).entries()).abs_upper().sqrt()
        require((d + R) ** 2 < bound, "affine tube")
    return A(22), [2 * J[i, j] for i, j in pairs], bound


def affine_accepts(dots, labels=(0, 1)):
    a, b, c = price(labels)
    return a + dot(b, [dots[e] for e in pairs]) <= c


def run():
    for l in LABELS:
        entry_tests(l)
    for i, (r, w) in enumerate(GRAM):
        tube(r, w, full=(i == 0))
    tube(84, [0, 4494955, 4525402, 979643], True, True)
    tube(209, [1, 1, 0, 0], True)
    for labels in AFFINE:
        price(labels)
        print("Affine", labels, AFFINE[labels][0], "/ 10000")
    w = GRAM[0][1]
    near = [
        dot([A(x) / sum(w) for x in w], col)
        for col in zip(*(point(l, False) for l in LABELS))
    ]
    sample = {e: x + A(0, A(".014")) for e, x in zip(pairs, near)}
    require(mixture_accepts(sample, w))


if __name__ == "__main__":
    run()
