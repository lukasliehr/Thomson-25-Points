"""One affine statistic on unordered dots. Each test is independent of hull."""

import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from chartplus.check import (
    BALL,
    A,
    Mat,
    centers,
    cross,
    dot,
    eye,
    pairs,
    positive,
    require,
    vertices,
)

LIMIT = {0: ".0048", 1: ".0052", 429: ".009", 6066: ".0105", "segment": ".00033"}


def unit(x):
    return [v / dot(x, x).sqrt() for v in x]


def center(label):
    return Mat(centers.read(label)[0])


def midpoint():
    # A fixed orthogonal matrix from near-optimal alignment. Optimality is not used.
    a = unit(list(map(A, [-3254385493, -1196027479, 9379685141])))
    c = unit(cross(a, list(map(A, [908308127, -9913350104, -948928904]))))
    b = cross(c, a)
    p, q = center(0), center(1) * Mat([a, b, c]).transpose()
    return (p + q) / 2, (q - p) / 2


def projection(M):
    return M * (M.transpose() * M).inv() * M.transpose()


def preliminary(M, s, eps):
    # m_i^T H m_i, in Frobenius coordinates on symmetric H
    t = A(2).sqrt()
    F = Mat(
        [
            [a * a, b * b, c * c, t * a * b, t * a * c, t * b * c]
            for a, b, c in M.tolist()
        ]
    )
    positive(F.transpose() * F - eye(6) * A("1.79") ** 2)
    positive(eye(3) * A("8.4") - M.transpose() * M)
    h = ((2 + s.sqrt()) * s.sqrt() + eps) / A("1.79")
    require(h < 1)
    return s + A("8.4") * (h / (1 + (1 - h).sqrt())) ** 2


def lifted(S, M):
    A0 = Mat(75, 75)
    rotations = Mat(75, 3)
    radial = Mat(75, 25)
    for i, m in enumerate(M.tolist()):
        for a, v in enumerate(m):
            radial[3 * i + a, i] = v
            for b, w in enumerate(cross(m, [int(a == c) for c in range(3)])):
                rotations[3 * i + a, b] = w
            for j in vertices:
                A0[3 * i + a, 3 * j + a] = S[i, j]
    return A0 + rotations * rotations.transpose(), radial * radial.transpose()


def one(label):
    M = center(label)
    S = eye(25) - projection(M)
    limit = A(LIMIT[label])
    end = preliminary(M, limit, A(0))
    H, F = lifted(S, M)
    k, c = A(5), A(".335")
    positive(H + F * k - eye(75) * c)
    start = (A(BALL[label]) / 1000) ** 2
    require(end > start)
    for x in [start, end]:
        require(c * x - k * x * x / 4 > limit)
    return S


def segment():
    M, D = midpoint()
    J = eye(25) - projection(M)
    alpha = A(".01")
    S = J - projection(J * D) * (1 - alpha)
    limit = A(LIMIT["segment"])
    eps2 = sum(dot(row, row) ** 2 for row in D.tolist())
    r2 = sum(v * v for v in D.entries())
    require(eps2 < A(".0025") ** 2)
    end = preliminary(M, limit / alpha, A(".0025"))
    require(A(".04") < end < A(".16"))
    H, F = lifted(S, M)
    d = Mat([D.entries()])
    axis = d.transpose() * d / r2
    start = A(".124") ** 2 - r2
    require(0 < start < A(".02"))
    for low, high, k, c, h, far in [
        (start, A(".02"), "5", ".073", ".0633", False),
        (A(".02"), A(".04"), ".4", ".029", ".0193", False),
        (A(".04"), end, ".1", ".013", ".0032", True),
    ]:
        k, c, h = map(A, (k, c, h))
        positive(H + F * k + axis * h - eye(75) * c)
        for x in [low, high]:
            u2 = x if far else (x - start) * (x - start) / (4 * r2)
            require(c * x - h * u2 - k * (x * x + eps2) / 4 > limit)
    require(alpha * r2 < A(".000103"))
    require((alpha * r2).sqrt() + A(".008") < limit.sqrt())
    return S


@lru_cache(maxsize=5)
def price(label):
    S = segment() if label == "segment" else one(label)
    return sum(S[i, i] for i in vertices), [2 * S[i, j] for i, j in pairs]


def accepts(dots, label="segment", perm=None):
    """Use Arb intervals on the 300 unordered dots. Perm maps reference to input."""
    if perm is None:
        perm = list(vertices)
    require(sorted(perm) == list(vertices))
    a, b = price(label)
    return a + dot(b, [dots[tuple(sorted((perm[i], perm[j])))] for i, j in pairs]) <= A(
        LIMIT[label]
    )


if __name__ == "__main__":
    for label, value in LIMIT.items():
        price(label)
        for k in [0, 1] if label == "segment" else [label]:
            P = center(k).tolist()
            require(accepts({(i, j): dot(P[i], P[j]) for i, j in pairs}, label))
        print(f"Label {label} passed with affine budget {value}")
