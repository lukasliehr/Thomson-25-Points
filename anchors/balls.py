"""Directed stopping tests in retained tuple distance."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from chartplus.check import centers, derivative, eye, A, Mat, positive, require, dot

LABELS = {
    0: ((8, 9), (22, 24), (6, 5), (12, 11)),
    1: ((3, 10), (7, 8), (24, 19), (14, 5)),
    429: ((21, 22), (6, 5), (17, 16), (10, 3)),
    6066: ((10, 2), (23, 20), (13, 4), (16, 7)),
}
TARGET = {0: 2333, 1: 2333, 429: 2205, 6066: 2382}
L = A("3.1")
C = A("2.178")


def margin(score):
    require(score < 1, "trial score")
    return L * (1 - score.sqrt())


def link(length, diag):
    require(length > 0, "cross chord")
    if diag:
        require(length**2 < 2, "short chord")
        return max(A(0), (1 - 1 / (L * length**3)).upper()) ** 2
    return (C / (L * length**4)) ** 2


def chart(label, Hbound, labels=None):
    P, T, R, *_ = centers.read(label)
    ax = LABELS[label] if labels is None else labels
    ids = range(25)
    anchor, missing = zip(*ax)
    g, H, _, _ = derivative(P, T, R, label)
    M = Mat(
        [
            [H[i, j] for j in range(50) if j // 2 not in missing]
            for i in range(50)
            if i // 2 in anchor
        ]
    )
    positive(eye(8) * Hbound**2 - M * M.transpose())
    require(dot(g, g) < A("1e-18"), "gradient")
    r = {(i, j): (2 - 2 * dot(P[i], P[j])).sqrt() for i in ids for j in ids if i != j}
    d = A("1.00013")
    t = A(".016")
    require(d * d * (1 - t * t) > 1, "chart")
    lo = {(i, j): s - A("1.415") * d * t for (i, j), s in r.items()}
    require(all(v > 0 for v in lo.values()), "positive chords")

    def upper(p):
        return max(sum(1 / lo[i, j] ** p for j in ids if i != j).upper() for i in ids)

    h = (
        6 * d**3 * ((upper(4) ** 2 + 4 * upper(8)).sqrt() + upper(8).sqrt())
        + 6 * d**4 * (upper(3) ** 2 + upper(6)).sqrt()
        + 3 * t * d**5 * upper(2)
    )
    return r, h


def bound(label, Hbound, delta, labels=None):
    require(0 < delta <= A(".016"), "radius")
    ax = LABELS[label] if labels is None else labels
    r, h = chart(label, Hbound, ax)
    score = sum(
        link(r[a, q] + (delta if p == q else -delta), p == q)
        for a, p in ax
        for b, q in ax
    )
    err = A("1e-9") + Hbound * delta + h * delta**2 / 2
    D = err / (margin(A(".85")) * margin(score)).sqrt()
    return D, (D**2 + delta**2).sqrt()


HMAX = {0: 169, 1: 169, 429: 155, 6066: 173}
RADII = {0: 78, 1: 78, 429: 79, 6066: 78}


def verify():
    for label in LABELS:
        R = A(RADII[label]) / 10000
        d, t = bound(label, A(HMAX[label]) / 10, R)
        require(t < A(TARGET[label]) / 10000, "partial alignment")
        print(label, "retained radius", RADII[label], "/10000, total distance bound", t)


if __name__ == "__main__":
    verify()


def coordinate_box(label):
    """Use the exact chord formula in a single chart for all 19 free rows."""
    from anchors.box import gauge

    P, *_ = centers.read(label)
    M = [p for a, p in LABELS[label]]
    frame, t, z = gauge(P, M)
    q = A(".001")
    b = 2 * q * q
    d = q * q / (1 - (abs(t) + q) ** 2)
    require(abs(t) + q < 1, "meridian")
    for row in z.values():
        u = dot(row, row)
        require(u > b, "stereographic row")
        d += 4 * b / ((1 + u) * (1 + (u.sqrt() - b.sqrt()) ** 2))
    require(d < (A(RADII[label]) / 10000) ** 2, "box radius")
    print(label, "39 half-widths .001, retained distance below", d.sqrt())


if __name__ == "__main__":
    for label in LABELS:
        coordinate_box(label)
