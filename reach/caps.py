"""Extend the infinite line test using two additional stationary comparisons.

Requires the .45 inertia bound from rigorous/check.py and the reach segment.
"""

from source import A, get, tube, geometry, dot, require
from preflight import bound, jets, norm
from angular import check, tail

RADIUS = A(".054")
START = A(".084")
OFFSET = A(".098")


def station(left):
    name = "before" if left else "after"
    end = A(".112" if left else ".120")
    r = A(".091" if left else ".087")
    P, T, R, D, e, p, q, length, direction, w = get(name)
    x0 = -OFFSET if left else length + OFFSET
    residual = [
        dot(P[i], P[j]) - p[k] - x0 * direction[k] for k, (i, j) in enumerate(e)
    ]
    tol = A("1e-8")
    require(abs(dot(residual, direction)) < tol, "center coordinate")
    half = max((OFFSET - START).upper(), (end - OFFSET).upper()) + tol
    require(
        (RADIUS + dot(residual, residual).sqrt()) ** 2 + half**2 < r * r, "chart radius"
    )
    print("Station", name, "radius", r, flush=True)
    geometry.stress(P, e, exterior_radius=r)
    geometry.orientation(P, e, reference_only=True)
    require(A("1.06") ** 2 * A("8.3") > A("9.17"))
    require(A(".03") + A("1.06") * A(".002") < A(".033"))
    z2 = (21 * r * r + A(".1") * A(".033") ** 2) / A(".88")
    d2 = (
        z2
        + ((A(".45") + A(".04") + z2) / (A("8.3").sqrt() + (A("7.5") - z2).sqrt())) ** 2
    )
    require(d2 < A(".48") ** 2, "polar alignment")
    beta = A(".035")
    E, V, M = jets(P, T, R, D, [direction], [w], beta)
    tube.metric(P, T, D, V, False, e, exterior=True)
    require(A(".89") * A(6).sqrt() < A("2.2"))
    require(A(".90") / A(8).sqrt() < A(".319"))
    require(A(".78") * A(6).sqrt() / 8 < A(".24"))
    d = A(".48")
    K = r + A("2.2") * d * d
    require(A("1.914") / (1 - d * d / 4).sqrt() < A("1.98"))
    for s in map(A, [".17", ".13", ".115", ".106"]):
        require(s < K)
        for z in [s, K]:
            require(
                r + A(".916") * z * z + A(".319") * d**3 + A(".24") * d**4 < z,
                "metric contraction",
            )
        K = s
        d = A("1.98") * K
    norm(bound(P, T, V, e, direction), ".321")
    width = half + A(".321") * K * K + A(".319") * d**3 + A(".24") * d**4
    floor = E - A(".8") * (abs(w) * width + A("1e-10") * d) - beta * width * width / 2
    require(floor > A("243.812760299"), "projected energy")
    print("Station floor", floor, flush=True)
    args = tube.quadratic_rows(P, T, V, V * (K / A(".14")), True)
    tube.square_test(*args, M, False, K)
    return end


def outside(left, start):
    last = A(".32")
    params = tail(left, RADIUS, last)

    def visit(a, b, n):
        if check(*params, RADIUS, a, b):
            return 1
        require(n < 15, "unresolved angular interval")
        m = (a + b) / 2
        return 1 + visit(a, m, n + 1) + visit(m, b, n + 1)

    print("Angular nodes", visit(start, last, 0), flush=True)


if __name__ == "__main__":
    require(RADIUS < A(".081") and RADIUS**2 + START**2 < A(".010"))
    for left in [True, False]:
        outside(left, station(left))
    print("Graph 430 projected line test passed at radius .054")
