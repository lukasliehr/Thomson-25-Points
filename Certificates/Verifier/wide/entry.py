"""Affine entry tests for the larger neighborhoods, by the polar comparison of arcglobal/ENTRY.md."""

import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from chartplus.linear import center
from softplus.proof import A, eye, positive, require
from wide.chart import LABELS, radius

FLOORS = {0: 8315, 1: 8315, 429: 8311, 6066: 8329}
# A stationary X with E(X) <= U and |J_P X|^2 at most this many hundred-thousandths belongs to the candidate orbit.
LIMITS = {0: 21870, 1: 21870, 429: 20045, 6066: 20104}


@lru_cache(maxsize=4)
def check(l):
    """The bound on |J_P X|^2 forces an alignment of X to P within the new radius."""
    M = center(l)
    B = M.transpose() * M
    trace = sum(B[i, i] for i in range(3))
    floor = A(FLOORS[l]) / 1000
    positive(B - eye(3) * floor)
    m = sum(x * x for x in (B - eye(3) * (trace / 3)).entries()).abs_upper().sqrt()
    s, gap = A(LIMITS[l]) / 100000, 25 - trace
    e = max(gap.abs_upper(), (gap - s).abs_upper())
    den = (floor.sqrt() + (A(25) / 3 - A(".1934") - s).sqrt()) ** 2
    require(s + ((m + A(".274") + A(".817") * s) ** 2 + e**2 / 3) / den + gap < radius(l) ** 2)
    return s


def enlarge(union):
    """Let lens/union.py use the cutoffs above. The projectors come first, since they check the smaller cutoffs."""
    for l in LABELS:
        union.projector(l)
        check(l)
    union.LIMITS.update(LIMITS)


if __name__ == "__main__":
    for l in LABELS:
        print("Label", l, "radius", float(radius(l)), "cutoff", float(check(l)))
