"""Directed enclosures of all compatible completions from 39 input intervals."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from net.triangles import A, plans, guard, require, reconstruct
from anchors.balls import dot
from center.omitbox import magnitude, minus
from net.boxes import reference, rotation, NATIVE
from center.omitbox import force, square
from anchors.box import enclose
from anchors.solver import fixed_box
from refined.geometry import admissible
from arcglobal.nearest import radius


def normalized(row):
    d2 = sum(square(v) for v in row)
    require(d2 > 0, "unit proposal")
    return [v / d2.sqrt() for v in row]


def propose(Y, ax):
    # This first map is only for generating trial points. None of its
    # clipping assumptions is imposed on the final enclosure.
    r = [A(".72")] * 4
    s = [[A("1.45")] * 4 for _ in ax]
    U, _, _ = fixed_box(Y, ax, r, s, 24)
    X = {j: normalized(v) for j, v in U.items()}
    for _ in range(16):
        out = {}
        for i, k in ax:
            a = Y[i]
            v = force(a, [x for j, x in {**Y, **X}.items() if j not in (i, k)])
            require(v is not None, "force")
            d = 2 / (A(1) / 4 + (A(1) / 16 + 4 * sum(square(z) for z in v)).sqrt())
            row = [((1 - d / 2) * u - d * d.sqrt() * t).mid() for u, t in zip(a, v)]
            out[k] = normalized(row)
        X = out
    return X


def bound(plan, lengths):
    """Output retained intervals, point proposals, joint error and all Gram intervals, or None."""
    try:
        Y = reconstruct(plan, lengths)
        ax = plan[1]
        P = propose(Y, ax)
        res = enclose(Y, ax, P, score_limit=".976")
        if res is None:
            return None
        D, H = res
        dots = {e: 1 - x * x / 2 for e, x in H.items()}
        return Y, P, D, dots
    except (ValueError, ArithmeticError, ZeroDivisionError):
        return None


def possible(plan, lengths):
    """IDs still possible with this plan and these length intervals."""
    v = bound(plan, lengths)
    if v is None:
        return list(plan[-1])
    good = set(admissible(v[-1]))
    return [i for i in plan[-1] if i in good]


def demo(width):
    out = []
    guard()
    for label, i in NATIVE.items():
        P = reference(label)
        for k, plan in enumerate(plans()):
            if i not in plan[-1]:
                continue
            R = rotation(P, *plan[2][0])
            h = A(0, A(width).upper())
            lengths = {e: (2 - 2 * dot(R[e[0]], R[e[1]])).sqrt() + h for e in plan[3]}
            res = bound(plan, lengths)
            require(res is not None, ("inconclusive", label, k))
            Y, T, D, _ = res
            error = D + magnitude(
                [x for j, p in {**Y, **T}.items() for x in minus(p, R[j])]
            )
            require(error < radius(label), ("classification", label, k, error))
            out.append(error.upper())
    require(len(out) == 35, "reference tests")
    print(
        len(out), "inverse boxes, half-width", width, "maximum total distance", max(out)
    )


if __name__ == "__main__":
    demo(".0000008")
