"""Directed residual enclosures in a rotation gauge with 39 coordinates."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from anchors.balls import centers, A, dot, require, C, link, margin, TARGET, LABELS
from center.omitbox import force, minus, square, magnitude
from kernel import cross, pairs


def gauge(P, M):
    """Choose a pole and a meridian at a known tuple and encode the other rows."""
    keep = [j for j in range(25) if j not in M]
    a = keep[0]
    b = next(j for j in keep[1:] if abs(dot(P[a], P[j])) < A(".615"))
    z = P[a]
    t = dot(z, P[b])
    u = [(x - t * y) / (1 - t * t).sqrt() for x, y in zip(P[b], z)]
    v = cross(z, u)
    coords = {}
    for i in keep:
        if i not in (a, b):
            h = 1 - dot(P[i], z)
            require(h > 0, "projection pole")
            coords[i] = [dot(P[i], w) / h for w in (u, v)]
    return (a, b, z, u, v), t, coords


def decode(frame, t, z):
    a, b, k, u, v = frame
    require(len(z) == 19 and a != b and a not in z and b not in z, "chart labels")
    require(abs(t) < 1, "height")
    keep = {a: k, b: [t * h + (1 - square(t)).sqrt() * i for h, i in zip(k, u)]}
    for l, (x, y) in z.items():
        w = square(x) + square(y)
        keep[l] = [
            (2 * x * i + 2 * y * j + (w - 1) * h) / (1 + w) for i, j, h in zip(u, v, k)
        ]
    return keep


def enclose(Y, labels, proposal, *, score_limit=".85"):
    """Use unit proposals for all omitted rows, with all rows in common axes."""
    a, p = zip(*labels)
    require(len(a) == 4 and len(set(a + p)) == 8 and set(a) <= set(Y), "matching")
    require(set(p) == set(proposal) and set(Y) == set(range(25)) - set(p), "partition")
    X = {**Y, **proposal}
    chords = {}
    for i, j in pairs:
        s = 2 - 2 * dot(X[i], X[j])
        if not s > 0:
            return None
        chords[i, j] = chords[j, i] = s.sqrt()
    if not all(chords[i, j] ** 2 < 2 for i, j in labels):
        return None
    score = sum(link(chords[k, j], i == j) for k, i in labels for j in p)
    if not score < 1:
        return None
    rows = [force(Y[i], [X[j] for j in X if j != i]) for i in a]
    if any(v is None for v in rows):
        return None
    err = magnitude([x for v in rows for x in v])
    d = (err / (margin(A(score_limit)) * margin(score)).sqrt()).upper()
    return d, {
        (i, j): chords[i, j] + A(0, (A(int(i in p) + int(j in p)).sqrt() * d).upper())
        for i, j in pairs
    }


def example(label, radius):
    P, *_ = centers.read(label)
    ax = LABELS[label]
    M = [p for a, p in ax]
    frame, t, z = gauge(P, M)
    e = A(0, A(radius).upper())
    Y = decode(frame, t + e, {j: [a + e, b + e] for j, (a, b) in z.items()})
    result = enclose(Y, ax, {j: P[j] for j in M})
    require(result is not None, "inverse guards")
    D, intervals = result
    E = magnitude([x for i in Y for x in minus(Y[i], P[i])])
    total = (E**2 + D**2).sqrt()
    require(
        len(intervals) == 300 and total < A(TARGET[label]) / 10000,
        "local classification",
    )
    print(
        label,
        "pole, meridian",
        frame[:2],
        "39 half-widths",
        radius,
        "aligned bound",
        total,
    )


def verify():
    require(C**2 > A(128) / 27 and margin(A(".85")) > A(".24"), "inverse constants")
    require(
        20 * A(".615") ** 2 > A("8.54") - 1
        and 4 / A(".5838") ** 2 - 1 < A("3.28") ** 2,
        "gauge",
    )
    for label in LABELS:
        example(label, ".0001")


if __name__ == "__main__":
    verify()
