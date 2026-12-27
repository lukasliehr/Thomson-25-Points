"""Rigorous entry tests in the 300 unordered dot products, independent of hull."""

import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from chartplus.check import (
    BALL,
    RADIUS,
    WEAK,
    A,
    Mat,
    centers,
    derivative,
    dot,
    eye,
    pairs,
    positive,
    require,
    vertices,
    weak_axis,
)

# Exact decimal thresholds in all-pair dot coordinates, in thousandths.
OUTER = {0: 575, 1: 584, 429: 509, 6066: 567}
INNER = {0: 357, 1: 374, 429: 509, 6066: 567}
# An alternative using only linear dot functionals, with the inertia bound.
SPAN = {0: 32, 1: 33, 429: 23, 6066: 30}


@lru_cache(maxsize=4)
def target(label):
    P, T, R, _, _ = centers.read(label)
    p = Mat(P)
    B = p.transpose() * p
    positive(B - eye(3) * A("8.31"))
    require(sum(v * v for v in (B - eye(3) * (A(25) / 3)).entries()) < A(".041") ** 2)
    V = p * B.inv()
    J = eye(25) - V * p.transpose()
    span = [2 * J[i, j] for i, j in pairs]
    center = [dot(P[i], P[j]) for i, j in pairs]
    axes = []
    if label in WEAK:
        _, _, basis, _ = derivative(P, T, R, label)
        W = weak_axis(basis, label)
        for row in W.tolist():
            F = Mat(
                [
                    [
                        row[2 * i] * T[2 * i][a] + row[2 * i + 1] * T[2 * i + 1][a]
                        for a in range(3)
                    ]
                    for i in vertices
                ]
            )
            Z = F * V.transpose()
            Z = (Z + Z.transpose() - V * p.transpose() * Z) / 2
            M = (Z + Z.transpose()) / 2
            require(sum(t * t for t in (M * p * 2 - F).entries()) < A("1e-18"))
            centers.kernel.norm(M, ".12")
            axes.append([2 * M[i, j] for i, j in pairs])
        centers.kernel.norm(Mat(axes), ".347")
    return center, span, axes


def tests(label):
    target(label)
    outer, inner = A(OUTER[label]) / 1000, A(INNER[label]) / 1000
    d = A(RADIUS[label]) / 1000
    # Invert the squared Gram difference comparison on the small branch.
    require(4 * outer**2 / A("8.31") < A(".2"))
    require(outer**2 < (A("8.31") - d * d / 2) * d * d)
    ball = A(BALL[label]) / 1000
    require(inner**2 < (A("8.31") - ball * ball / 2) * ball * ball)
    s = A(SPAN[label]) / 1000
    m = A(".425")
    lo = A(25) / 3 - m - s
    den = (lo.sqrt() + A("8.31").sqrt()) ** 2
    require(s + ((m + A(".041") + A(".817") * s) ** 2 + s * s / 3) / den < d * d)
    if label in WEAK:
        require(
            A(2).sqrt() * A(".12") + A("1.00001") * d / (4 * (1 - d * d / 4).sqrt())
            < A(".222")
        )
        require(A(2).sqrt() * A("1e-9") * d < A("1e-9"))
        require(A(".222") / (A("8.31") - d * d / 2) < A(".027"))

    print(
        f"Label {label}: all-pair radii {INNER[label]}/1000 and {OUTER[label]}/1000, span budget {SPAN[label]}/1000"
    )


def accepts(dots, label, perm=None, *, inertia=False):
    """Dots are Arb intervals. perm maps reference to input. inertia=True needs m < .425."""
    if perm is None:
        perm = list(vertices)
    require(sorted(perm) == list(vertices))
    center, span, axes = target(label)
    values = [dots[tuple(sorted((perm[i], perm[j])))] for i, j in pairs]
    delta = [v - c for v, c in zip(values, center)]
    r2 = sum(v.abs_upper() ** 2 for v in delta)
    if r2 <= (A(INNER[label]) / 1000) ** 2:
        return True
    allowance = None
    if r2 <= (A(OUTER[label]) / 1000) ** 2:
        allowance = A(".027") * r2
    if inertia and 22 + dot(span, values) <= A(SPAN[label]) / 1000:
        q = A(".222") * (A(RADIUS[label]) / 1000) ** 2
        allowance = min(allowance, q) if allowance is not None else q
    if allowance is None:
        return False
    if not axes:
        return True
    projection = sum(dot(row, delta).abs_upper() ** 2 for row in axes).sqrt()
    return projection + allowance + A("1e-9") <= A(WEAK[label]) / 1000


MATCH = {
    0: "abcdefghijklmnopqrstuvwxy",
    1: "abcdefghijklmnopqrstuvwxy",
    429: "fgoneabhpwvumdcirqxytlkjs",
    6066: "muldenvytskcafopwxrjibghq",
}
TUBES = {(0, 1): 219, (0, 429): 76, (429, 6066): 360}


@lru_cache(maxsize=4)
def matched(label):
    perm = [ord(v) - 97 for v in MATCH[label]]
    require(sorted(perm) == list(vertices))
    ordered = {
        tuple(sorted((perm[i], perm[j]))): c
        for (i, j), c in zip(pairs, target(label)[0])
    }
    return [ordered[e] for e in pairs]


def tube(label, other):
    p, q = map(matched, (label, other))
    a, b = [A(INNER[k]) / 1000 for k in (label, other)]
    d = sum((x - y) ** 2 for x, y in zip(p, q)).sqrt()
    x = (d * d + a * a - b * b) / (2 * d)
    require(0 < x < d)
    r = A(TUBES[label, other]) / 1000
    require(r * r + x * x < a * a and r * r + (d - x) ** 2 < b * b)
    print(f"Segment {label} to {other}, radius {TUBES[label, other]}/1000")


def segment_accepts(dots, label=0, other=1):
    """Use the common reference labeling in MATCH. Every input dot is an Arb."""
    p, q = map(matched, (label, other))
    d = [v - u for u, v in zip(p, q)]
    z = [dots[e] - (x + y) / 2 for e, x, y in zip(pairs, p, q)]
    a, b = [(A(INNER[k]) / 1000) ** 2 for k in (label, other)]
    base = sum(x.abs_upper() ** 2 for x in z) + dot(d, d) / 4 - (a + b) / 2
    return base <= (dot(d, z) + (b - a) / 2).abs_lower()


if __name__ == "__main__":
    for label in RADIUS:
        tests(label)
        center, _, axes = target(label)
        w = {0: ".0206", 1: ".0215", 429: ".0293", 6066: ".0327"}[label]
        sample = {e: v + A(0, A(w)) for e, v in zip(pairs, center)}
        require(accepts(sample, label))
        if axes:
            require(
                A(".222") * (A(RADIUS[label]) / 1000) ** 2
                + A("1e-9")
                + A(99 + label) / 1000
                < A(WEAK[label]) / 1000
            )
            # One uncertain dot spans a substantial interval. It need not
            # produce a realizable matrix at its endpoints.
            k = min(range(300), key=lambda k: float(sum(a[k] ** 2 for a in axes)))
            sample = {e: v for e, v in zip(pairs, center)}
            sample[pairs[k]] += A(0, A(".57"))
            require(accepts(sample, label))
        sample = {e: v + A(0, A(".1")) for e, v in zip(pairs, center)}
        require(not accepts(sample, label, inertia=True))
    for label, other in TUBES:
        tube(label, other)
        p, q = map(matched, (label, other))
        # The first and last segment midpoint boxes are wide in all 300 dots.
        w = {(0, 1): ".012", (0, 429): ".004", (429, 6066): ".019"}[label, other]
        sample = {e: (x + y) / 2 + A(0, A(w)) for e, x, y in zip(pairs, p, q)}
        require(segment_accepts(sample, label, other))
