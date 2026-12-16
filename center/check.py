"""Global conformal convexity and an explicit 44-coordinate slice."""

from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "contraction"))
from spectral.check import hermite
from kernel import central, positive, norm, eye, A, Mat, dot, require

RADIUS = F(1001, 10**6)
CURVATURE = F(375, 2)


def rational():
    # The moment polynomial is a minorant for every distinct tuple, even
    # when the stationary equations and the energy cutoff do not hold.
    b = hermite(["1.9421", "1.7008", "1.2906", ".7477"], 1)
    require(min(b) > 0 and (625 * b[0] - 25 * sum(b)) / 2 > F("243.5"))
    require(3 * b[2] / 4 > F(".3585") and F(".817") ** 2 > F(2, 3))
    require(sum((2 * i - 26) ** 2 for i in range(1, 26)) == 5200)
    # sqrt(T) <= (T/c+c)/2, c=238.
    c = F(238)
    d = F("243.5") - CURVATURE - (5200 * F(25, 3) / c + c) / 8
    slope = 5200 * F(".817") / (8 * c)
    require(4 * F(".3585") * d > slope**2, "boost curvature")
    print("Boost curvature >", CURVATURE, "on the entire hyperbolic parameter space")
    force = F(".01645")
    j = 25 - F(25, 3) - F(".202")
    require(j * (RADIUS - RADIUS**2) > force, "centering distance")
    U = F("243.812760299")
    # cosh(t)-1 <= (t^2/2)/(1-t^2/12).
    require(U * (RADIUS**2 / 2) / (1 - RADIUS**2 / 12) < F(".000123"))
    print("Centering distance < .001001 and energy increase < .000123")
    op = F("2.9")
    err = op * 5 * RADIUS
    require(err < 7 and F(".58") + RADIUS + 2 * err / (7 - err) < F(".586"), "gauge")
    require(F("1.375") + 5 * RADIUS < F("1.381"))
    chord = F(".586")
    require(chord * chord * (1 - chord * chord / 4) < F(".561") ** 2, "tangent radius")
    require(F(".561") ** 2 < F(".68") ** 2 * (1 - F(".561") ** 2))
    require(op * F(".68") * F(".246") < F(".49"), "contraction")


def frame():
    P, T, R, _, _ = central(0)
    p = Mat(P)
    norm(p, "2.9")
    B = Mat(T).transpose()
    H = eye(50) - R * (R.transpose() * R).inv() * R.transpose()
    S = B * H * B.transpose()
    positive(S - eye(3) * A("16.55"))
    D = H * B.transpose() * S.inv()
    norm(D, ".246")
    return P, T, R, B, D


def orthogonal(R, B):
    # Householder frames for ker R^T intersect ker B. Orthogonality follows
    # algebraically. The nonzero denominators are checked on actual data.
    M = Mat([list(r) + list(b) for r, b in zip(R.tolist(), B.transpose().tolist())])
    W = eye(50)
    for j in range(6):
        w = [M[i, j] if i >= j else A(0) for i in range(50)]
        r = dot(w, w).sqrt()
        require(r > 0, "rank")
        w[j] += r if w[j].mid() >= 0 else -r
        c = Mat([[t] for t in w])
        denom = dot(w, w)
        require(denom > 0, "Householder denominator")
        H = eye(50) - c * c.transpose() * (2 / denom)
        M = H * M
        W = W * H
    Z = Mat([r[6:] for r in W.tolist()])
    require(Z.ncols() == 44)
    return Z


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--boost-only",
        action="store_true",
        help="omit the separate 44-coordinate frame",
    )
    args = parser.parse_args()
    rational()
    if not args.boost_only:
        P, T, R, B, D = frame()
        orthogonal(R, B)
        print("44 real parameters. Centroid reconstruction Lipschitz factor < .49.")
