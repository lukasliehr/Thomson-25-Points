"""One-sided exclusion and orbit classification in 39 retained coordinates."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from anchors.solver import fixed_box
from anchors.balls import A, C, L, centers, LABELS
from arcglobal.nearest import radius
from anchors.box import gauge, decode
from anchors.box import magnitude, minus, square, dot, require, pairs


def check_box(keep, labels, R, F, ref=None, steps=48):
    """For the stated matching AND chord bounds. Inconclusive guards return open."""
    try:
        proposal, error, _ = fixed_box(keep, labels, R, F, steps)
        if ref is not None:
            P, *_ = centers.read(ref)
            w = magnitude(
                [v for j, y in {**keep, **proposal}.items() for v in minus(y, P[j])]
            )
            if w + error < radius(ref):
                return "candidate orbit"
        e = A(0, error)
        X = dict(keep)
        for k, y in proposal.items():
            X[k] = [v + e for v in y]
            unit = sum(square(v) for v in X[k]) - 1
            if unit.is_finite() and not unit.contains(0):
                return "nonunit"
        r = {}
        for i, j in pairs:
            s = 2 - 2 * dot(X[i], X[j])
            if s < A(".5838") ** 2 or s > 4:
                return "separation"
            lo = max(s.lower(), (A(".5838") ** 2).lower())
            hi = min(s.upper(), A(4))
            r[i, j] = r[j, i] = lo.union(hi).sqrt()
        score = A(0)
        for i, (a, p) in enumerate(labels):
            if r[a, p] > R[i]:
                return "short chord"
            v = 1 - 1 / (L * r[a, p] ** 3)
            if v > 0:
                score += square(v)
            for j, (_, t) in enumerate(labels):
                if i == j:
                    continue
                if r[a, t] < F[i][j]:
                    return "cross chord"
                score += square(C / (L * r[a, t] ** 4))
        if score > A(".85"):
            return "matching score"
        center = [sum(row) for row in zip(*X.values())]
        if sum(square(z) for z in center) > A(".01645") ** 2:
            return "centroid"
        if sum(1 / r[i, j] for i, j in pairs) > A("243.812760299"):
            return "energy"
        for i, y in X.items():
            g = [A(0) for _ in range(3)]
            for j, x in X.items():
                if j == i:
                    continue
                t = dot(x, y)
                g = [h + (z - t * w) / r[i, j] ** 3 for h, z, w in zip(g, x, y)]
            if any(v.is_finite() and not v.contains(0) for v in g):
                return "force"
    except (ValueError, ArithmeticError, ZeroDivisionError):
        return "open"
    return "open"


def example(label):
    P, T, *_ = centers.read(label)
    ax = LABELS[label]
    M = [p for a, p in ax]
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
    fixed = {j for e in ax for j in e}
    frame, t, z = gauge(P, M)
    row = next(i for i in z if i not in fixed)

    def box(width, shift):
        h = A(0, A(width))
        data = {
            j: [a + h + (A(shift) if j == row else 0), b + h] for j, (a, b) in z.items()
        }
        return check_box(
            decode(frame, t + h, data), ax, R, F, label if shift == 0 else None
        )

    good = box(".0001", 0)
    require(good == "candidate orbit", "central classification")
    print(label, "central box", good, "shifted row", row)
    for shift in ["-.06", ".06"]:
        ans = box(".000001", shift)
        print("shift", shift, ans)
        require(ans not in ("candidate orbit", "open"), "shifted-box rejection")


if __name__ == "__main__":
    for label in LABELS:
        example(label)
