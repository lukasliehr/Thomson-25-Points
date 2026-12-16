"""A contraction on four closed unit balls for fixed chord bounds."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from anchors.balls import A, dot, centers, L, C, LABELS, TARGET, require
from anchors.box import gauge, decode, enclose
from center.omitbox import force, square, magnitude, minus


def max_interval(x, y):
    lo = max(x.lower(), y.lower())
    hi = max(x.upper(), y.upper())
    return lo.union(hi)


def min_interval(x, y):
    return -max_interval(-x, -y)


def normalize(row):
    # Euclidean projection onto the closed ball.
    t = max_interval(A(1), sum(map(square, row)))
    return [v / t.sqrt() for v in row]


def rate(R, F):
    require(len(R) == 4 and len(F) == 4 and all(len(row) == 4 for row in F), "bounds")
    terms = []
    for i, r in enumerate(R):
        require(r > 0 and r * r < 2, "short length")
        terms.append(max_interval(A(0), 1 - 1 / (L * r**3)))
        for j, s in enumerate(F[i]):
            if i == j:
                continue
            require(s > 0 and s <= 2, "cross length")
            terms.append((2 - s * s / 4) / (L * s**3))
    q = magnitude(terms)
    require(q < 1, "contraction")
    return q


def extend(a, y, s):
    b = 1 - s * s / 6
    t = dot(a, y)
    r2 = 2 - 2 * t + b * (dot(y, y) - 1)
    w = max_interval(r2, s * s)
    return [(v - t * u) / (w * w.sqrt()) for v, u in zip(y, a)]


def recover(a, S, r):
    u = 2 / (A(1) / 4 + (A(1) / 16 + 4 * sum(square(v) for v in S)).sqrt())
    u = min_interval(r * r, u)
    return [(1 - u / 2) * x - u * u.sqrt() * v for x, v in zip(a, S)]


def fixed_box(keep, labels, R, F, steps=48):
    """Enclose every compatible fixed point for the given chord constraints."""
    anchor, missing = zip(*labels)
    require(len(anchor) == 4 and len(set(anchor + missing)) == 8, "labels")
    require(set(keep) == set(range(25)) - set(missing), "partition")
    q = rate(R, F)
    actual = [keep[i] for i in anchor]
    fixed = [force(keep[i], [x for j, x in keep.items() if j != i]) for i in anchor]
    require(all(v is not None for v in fixed), "distinct anchors")
    weights = [min_interval(A(1), 1 / (L * r**3)) for r in R]

    def iterate(trial):
        out = []
        for i, a in enumerate(actual):
            S = fixed[i].copy()
            for j, y in enumerate(trial):
                if i == j:
                    continue
                h = extend(a, y, F[i][j])
                S = [v + w for v, w in zip(S, h)]
            row = recover(a, S, R[i])
            u = weights[i]
            out.append([(1 - u) * x + u * y for x, y in zip(trial[i], row)])
        return out

    # Use point proposals. Rigor depends only on the last interval residual.
    X = [[A(0) for k in range(3)] for i in missing]
    for _ in range(steps):
        X = [normalize([x.mid() for x in row]) for row in iterate(X)]
    err = magnitude([v for i, j in zip(iterate(X), X) for v in minus(i, j)])
    radius = (err / (1 - q)).upper()
    return {i: x for i, x in zip(missing, X)}, radius, q


def example(label):
    P, *_ = centers.read(label)
    ax = LABELS[label]
    M = [p for a, p in ax]
    frame, t, z = gauge(P, M)
    e = A(0, A(".0001"))
    Y = decode(frame, t + e, {j: [a + e, b + e] for j, (a, b) in z.items()})
    R = [A(".75") for i in M]
    F = [
        [
            A(0)
            if p == j
            else A(int(10 * float((2 - 2 * dot(P[a], P[j])).sqrt()))) / 10
            for j in M
        ]
        for a, p in ax
    ]
    for i, (a, p) in enumerate(ax):
        for j, q in enumerate(M):
            r2 = 2 - 2 * dot(P[a], P[q])
            require(
                r2 < R[i] ** 2 if p == q else r2 > F[i][j] ** 2, "reference in domain"
            )
    x, d, contract = fixed_box(Y, ax, R, F)
    require(contract < A(".691"), "example rate")
    total = magnitude([v for j, y in {**Y, **x}.items() for v in minus(P[j], y)]) + d
    require(total < A(TARGET[label]) / 10000, "classification")
    # Remove the example-specific chord assumptions by a separate unit trial.
    trial = {i: [v / dot(y, y).sqrt() for v in y] for i, y in x.items()}
    result = enclose(Y, ax, trial)
    require(result is not None, "unconditional inverse")
    D, _ = result
    posterior = (
        magnitude([v for j, y in {**Y, **trial}.items() for v in minus(P[j], y)]) + D
    )
    require(posterior < A(TARGET[label]) / 10000, "all compatible solutions")
    print(
        label,
        "rate below",
        contract,
        "conditional bound",
        total,
        "unconditional bound",
        posterior,
    )


def grid():
    from fractions import Fraction as Q

    lo = Q(".924")
    require(
        3 / Q(".5838") < Q("5.2") and 4 * Q("2.178") / (Q("3.1") * lo**5) < Q("5.2"),
        "derivative",
    )
    require(
        Q(".922") ** 2 > Q(".85") and Q(".922") + 4 * Q("5.2") / 500 < Q(".964"),
        "rounding",
    )
    require(Q("1.176") ** 2 < 2 and Q("2.178") ** 2 > Q(128, 27), "guard endpoints")
    # Round the squared entries directly as an alternative finite choice.
    t = [Q(0)]
    for k in range(58):
        t.append(Q("1.07") * t[-1] + Q(".00122"))
    require(Q("1.07") * Q(".85") + 16 * Q(".00122") < Q(".964") ** 2, "level sum")
    u = Q("3.1")
    require(
        (1 - 1 / (u * Q("1.175") ** 3)) ** 2
        < t[54]
        < (1 - 1 / (u * Q("1.193") ** 3)) ** 2,
        "short levels",
    )
    require(
        t[1] < (Q("2.178") / (16 * u)) ** 2 < t[2] and t[58] > Q(".85"), "cross levels"
    )
    print("Every admissible matching has a grid choice of contraction rate below .964.")


if __name__ == "__main__":
    grid()
    for label in LABELS:
        example(label)
