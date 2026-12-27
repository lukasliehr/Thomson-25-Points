"""One-sided tests for the intersection of one exported region and one chart."""

from pathlib import Path
from math import prod
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from arcglobal.entry import price, LIMITS
from arcglobal.nearest import radius
from center.omitbox import magnitude, minus
from lens.corridor import accepts, words, edge_list, edges
from lens.check import Q, A, require
from net.triangles import plans, edge, read_cases
from net.inverse import bound, NATIVE, reference, rotation, dot
from refined.geometry import admissible, PAIRS
from functools import lru_cache


@lru_cache(maxsize=1)
def frame():
    return read_cases(False)[1]


@lru_cache(maxsize=19)
def actual(i):
    p = frame()[i]
    return [edge(p[u], p[v]) for u, v in edge_list(words()[i])]


def selection(row):
    """Choose one compatible 39-length construction per matching."""
    E = actual(row["map"])
    options = [[] for _ in range(8)]
    for k, (j, _, _, measure, _, ids) in enumerate(plans()):
        if row["map"] not in ids:
            continue
        cuts = tuple(
            sorted(
                (measure.index(E[e]), l, h)
                for e, l, h in row["cuts"]
                if E[e] in measure
            )
        )
        volume = prod(h - l for e, l, h in cuts) * 595 ** (39 - len(cuts))
        options[j].append((volume, k, cuts))
    require(all(options), "all eight matchings")
    return [min(x)[1:] for x in options]


def group(rows):
    """Share a reconstruction box only when the plan and all its input intervals agree."""
    groups = {}
    for row in rows:
        choices = selection(row)
        row["plans"] = [k for k, _ in choices]
        for item in choices:
            groups.setdefault(item, []).append(row)
    require(sum(len(x) for x in groups.values()) == 8 * len(rows), "chart coverage")
    return groups


def fits(row, lengths):
    E = actual(row["map"])
    for k, l, u in row["cuts"]:
        x = lengths.get(E[k])
        if x is not None and (1000 * x < l or 1000 * x > u):
            return False
    return True


def necessary(row, dots):
    """Use the affine bounds from the given verified export in common labels."""
    p = frame()[row["map"]]
    total = 0
    lhs = A(0)
    for label, letters, w in row["matches"]:
        u = [p[letters.index(chr(97 + i))] for i in range(25)]
        x = [dots[edge(u[i], u[j])] for i, j in PAIRS]
        a, b, cut = price(label)
        if "wide_bound" in row:
            # Only the bridge export assumes the complete eight-shell proof.
            from wide.entry import check as wide_cut
            cut = wide_cut(label)
        s = a + dot(b, x)
        if s <= cut:
            return "local orbit"
        lhs += w * s
        total += w * LIMITS[label]
    # Keep the original normalization for the absolute weighted bound.
    q = Q(row["normalized_bound"]) * total / 100000
    if lhs >= A(q.numerator) / q.denominator:
        return "projection bound"
    return "open"


def gram_conditions(row, dots):
    if not all(x.is_finite() for x in dots.values()):
        return "open"
    i = row["map"]
    if i not in admissible(dots):
        return "hull"
    if not all(2 - 2 * t > 0 for t in dots.values()):
        return "open"
    lengths = {k: (2 - 2 * v).sqrt() for k, v in dots.items()}
    if not fits(row, lengths):
        return "cut"
    p = frame()[60]
    measured = [lengths[edge(p[a], p[b])] for a, b in edges]
    if "wide_bound" in row:
        from lens.corridor import lengths as reference_lengths
        width = A(".050" if i == 60 else ".045")
        if all(abs(x-y) <= width for x,y in zip(measured, reference_lengths(0))):
            return "local orbit"
    if accepts(measured):
        return "local orbit"
    result = necessary(row, dots)
    if result != "open":
        return result
    if sum(1 / x for x in lengths.values()) > A("243.812760299"):
        return "energy"

    def t(i, j):
        return A(1) if i == j else dots[edge(i, j)]

    for i in range(25):
        w = [(j, 1 / lengths[edge(i, j)] ** 3) for j in range(25) if i != j]
        for k in range(25):
            if k == i:
                continue
            v = sum(c * (t(j, k) - t(i, j) * t(i, k)) for j, c in w)
            if v.is_finite() and not v.contains(0):
                return "force"
    return "open"


def test(row, index, lengths):
    """Call on a verified leaf, a zero-based plan and 39 Arb chord intervals.

    Only 'open' needs subdivision for this intersection. Use every
    compatible plan and every leaf when covering a union.
    """
    plan = plans()[index]
    if row["map"] not in plan[-1]:
        return "other chart"
    require(set(lengths) == set(plan[3]), "measured chords")
    if not fits(row, lengths):
        return "cut"
    trial = bound(plan, lengths)
    if trial is None:
        return "open"
    try:
        Y, T, D, dots = trial
        entry_radius = radius
        if "wide_bound" in row:
            from wide.chart import radius as entry_radius
        for label in NATIVE:
            R = rotation(reference(label), *plan[2][0])
            d = magnitude([v for j, u in {**Y, **T}.items() for v in minus(u, R[j])])
            if d + D < entry_radius(label):
                return "local orbit"
        return gram_conditions(row, dots)
    except (ValueError, ArithmeticError, ZeroDivisionError):
        return "open"


def examples():
    # Test the orbit exit without requiring a particular tree leaf.
    good = 0
    for label, i in NATIVE.items():
        P = reference(label)
        row = {
            "map": i,
            "cuts": [],
            "matches": [(label, "abcdefghijklmnopqrstuvwxy", 1)],
            "normalized_bound": "8",
        }
        gram = {e: dot(P[e[0]], P[e[1]]) for e in PAIRS}
        require(necessary(row, gram) == "local orbit", "affine test")
        for k, plan in enumerate(plans()):
            if i not in plan[-1]:
                continue
            R = rotation(P, *plan[2][0])
            lengths = {
                e: (2 - 2 * dot(R[e[0]], R[e[1]])).sqrt() + A(0, A(".0000008").upper())
                for e in plan[3]
            }
            result = test(row, k, lengths)
            require(result in ("local orbit", "hull"), ("reference", label, k, result))
            good += 1
    require(good == 35, "reference tests")
    print("Combined tests", good, "closed reference boxes.")


if __name__ == "__main__":
    examples()
