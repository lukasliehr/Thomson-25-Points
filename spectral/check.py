"""Rational stress gap for every competitive stationary tuple, after tube/moments.py."""

from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tube.moments import legendre, solve
from math import floor, ceil


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def hermite(roots, power, endpoint=False):
    n = 2 * len(roots) + int(endpoint)
    rows = []
    for r in map(F, roots):
        p, d = legendre(1 - r * r / 2)
        rows.extend([p[:n] + [r**-power], d[:n] + [power * r ** (-power - 2)]])
    if endpoint:
        rows.append(legendre(F(-1))[0][:n] + [F(1, 2**power)])
    return solve(rows)


def hypotheses():
    # The unweighted moment and remainder budget is proved in tube/moments.py.
    roots = ["1.9421", "1.7008", "1.2906", ".7477"]
    b = hermite(roots, 1)
    m = []
    nodes = [F(i, 4) for i in range(-4, 5)]
    for x in nodes:
        h = F(5)
        for t in map(F, roots):
            h *= 1 - 2 * (1 - x) / (t * t)
        m.append(legendre(x)[0] + [F(".0024") * h * h])
    c = solve(m)
    require(
        min(b + c) > 0 and 2 * F("243.812760299") - 625 * b[0] + 25 * sum(b) < BUDGET,
        "energy",
    )
    return b, c[-1]


def products():
    nodes = [F(i, 4) for i in range(-4, 5)]
    mat = [legendre(x)[0] for x in nodes]
    out = {}
    for k in range(2, 5):
        for j in range(k, 5):
            out[k, j] = solve([r + [r[k] * r[j]] for r in mat])
    return out


BUDGET = F(479, 1000)
GAP = F(11, 4)


def up(x):
    return F(ceil(x * 10**8), 10**8)


def down(x):
    return F(floor(x * 10**8), 10**8)


def certificate(n=40):
    b, c = hypotheses()
    h = hermite(["1.64", "1.087"], 3, True)
    require(min(h[2:]) > 0, "nonnegative factors")
    d = [x - y / 2 for x, y in zip(h + [0] * 3, b)]
    base = 25 * d[0] + sum(b) / 2 - F(3, 100) * abs(d[1])
    require(base > 9, "diagonal")
    loss = sum(d[k] ** 2 / b[k] for k in range(2, 8))
    # If t is the ordered remainder sum, the loss from the diagonal
    # estimate is at most sqrt(loss*(BUDGET-t)) + t/4.
    require(loss >= BUDGET / 4 and loss * BUDGET < F(85, 100) ** 2, "loss")
    require(
        25 * b[0] - sum(b) < F(39, 2)
        and BUDGET * sum(b[1:]) < 1
        and sum(b[1:]) > BUDGET,
        "potential",
    )
    mult = products()
    worst = F()
    require(625 * b[0] - 25 * sum(b) > 486, "energy lower bound")
    defect = F(4, 5) * BUDGET * max(F(2, 7) / b[2], F(18, 35) / b[4])
    require(defect < F("1.02") ** 2, "quadratic frame error")
    alpha = F(25, 3) - F("2.6")
    beta = F(2, 3) * (5 - F("1.02")) - F("2.6")
    require(alpha > 0 and alpha * beta > F(5, 6) ** 2 / 3, "frame lower bound")
    require(F("2.6") > F(".175") ** 2 * F("9.17") ** 2, "kernel normalization")
    b = list(map(down, b))
    c = down(c)
    d = [up(abs(y)) for y in d]
    require(min(b + [c]) > 0, "rounded weights")
    for i in range(ceil(F(85, 100) * n)):
        lower, upper = F(i, n), F(i + 1, n)
        t = base - upper - GAP
        require(t > 0, "threshold")
        z = {k: up(h[k] / (t - 25 * h[k] / (2 * k + 1))) for k in range(2, 5)}
        require(
            min(z.values()) > 0 and all(min(row) >= 0 for row in mult.values()),
            "positive denominator",
        )
        q = [
            sum((2 if j != k else 1) * z[k] * z[j] * a[l] for (k, j), a in mult.items())
            for l in range(9)
        ]
        require(min(q) >= 0, "linearization")
        # Pick a scalar multiplier by a finite trial. Every successful
        # comparison uses only rational inequalities.
        amin = max([q[k] / b[k] for k in range(1, 8)] + [q[8] / c])
        seed = floor(amin * 1000)
        ok = False
        for step in (
            1,
            3,
            7,
            12,
            20,
            30,
            45,
            65,
            90,
            120,
            160,
            210,
            270,
            340,
            440,
            590,
            780,
            1050,
            1500,
            2200,
            3400,
            5100,
            7600,
        ):
            a = F(seed + step, 1000)
            if not a > amin:
                continue
            val = sum(d[k] ** 2 / (a * b[k] - q[k]) for k in range(2, 8))
            lam = down(min(4 * (a - q[8] / c), 2 * lower / val))
            require(
                lam >= 0 and a >= lam / 4 and q[8] <= (a - lam / 4) * c, "multipliers"
            )
            result = a * BUDGET - lam * lower + lam * lam * val / 4
            if result < F(21, 20):
                ok = True
                worst = max(worst, result)
                break
        require(ok, ("weighted block estimate", i, float(amin)))
    print(
        "Stress gap",
        GAP,
        "on the orthogonal complement of the constants and coordinates.",
    )
    print(
        "Loss bins",
        i + 1,
        "largest squared Frobenius bound below",
        (floor(100000 * worst) + 1),
        "/ 100000",
    )
    require(GAP / F("10.25") == F(11, 41), "normalized spectral gap")
    # The following implications use the later inertia and alignment estimates.
    mu = F(25, 3) - F(".348") - F(".03") ** 2 / 25
    err = F(25, 4 * 243)
    require(
        mu > 0 and GAP / mu < F(".345") and GAP - err > F("2.724"),
        "centered comparison",
    )
    require(GAP * (1 - F("1.765") / mu) - err > F("2.11"), "reference complement")
    print("Normalized Laplacian, fifth eigenvalue > 52/41.")
    print(
        "With the alignment and inertia bounds, the reference complement has gap > 2.11."
    )


if __name__ == "__main__":
    certificate()
