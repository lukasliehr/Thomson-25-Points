"""Sufficient stopping predicates for a future interval search.

Input is a mapping of sorted row-430 edges to (lower, upper) bounds in
chord lengths. Supply rigorous bounds, e.g. decimal strings or Arb balls.
The condition of separation at least .58 must already be established.
"""
from functools import lru_cache
from kernel import A, SELECTED, central, dot, edges, require


@lru_cache(maxsize=2)
def chord_centers(label):
    require(label in (0, 1))
    p = central(label)[0]
    return tuple((2 - 2*dot(p[i], p[j])).sqrt() for i, j in edges)


def accepts(box, label, *, stationary):
    """True proves the conclusion for this label. False is inconclusive."""
    errors = []
    for edge, center in zip(edges, chord_centers(label)):
        lo, hi = box[edge]
        errors.append((A(lo).union(A(hi)) - center).abs_upper())
    if stationary and all(d <= A(".013") for d in errors):
        return True
    if not all(d <= A(".020") for d in errors):
        return False
    if not sum(d*d for d in errors) <= A(".08307")**2:
        return False
    for weights in [(84,6,6,2,2), (24,32,32,6,6)]:
        total = sum(w*errors[e]**2 for w,e in zip(weights, SELECTED[label]))
        if not total <= 100*A(".0102")**2:
            return False
    return True


if __name__ == "__main__":
    for label in (0, 1):
        for r, stationary, ok in [(".00999", False, True),
                                  (".01299", False, False),
                                  (".01299", True, True),
                                  (".021", True, False)]:
            box = {e: (c-A(r), c+A(r)) for e,c in zip(edges, chord_centers(label))}
            require(accepts(box, label, stationary=stationary) == ok)
    print("Both center predicates passed the example boxes.")
