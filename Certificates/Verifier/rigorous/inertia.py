"""Use the harmonic squares retained at each leaf to bound the inertia tensor."""

from fractions import Fraction as F
import io
import struct
import numpy as np
from consistency.check import INTS, require
from tube.moments import legendre, solve

U = F(243812760299, 10**9)
RHO = F(2454, 1000)
LIMIT = F(425, 1000)
SCALE = 1 << 30


def frame_bound():
    # The older proof in tube/moments.py supplies the energy identity and R >= 0.
    m = []
    for r in map(F, ["1.9421", "1.7008", "1.2906", ".7477"]):
        p, d = legendre(1 - r * r / 2)
        m.extend([p[:8] + [1 / r], d[:8] + [1 / r**3]])
    b = solve(m)
    require(min(b) > 0, "Hermite coefficients")
    budget = 2 * U - 625 * b[0] + 25 * sum(b)
    c = max(F(2, 7) / b[2], F(18, 35) / b[4])
    require(RHO**2 > 5 and (RHO**2 - 5) ** 2 > F(4, 5) * c * budget, "frame norm")


def calibration(data, slack):
    # The NumPy solve proposes 16 weights. Exact integer products check the proposal.
    y = struct.unpack_from("<400i", data, 4 * 400)
    mat = np.array(y, dtype=np.float64).reshape(25, 16) / 2**26
    c = np.linalg.solve(mat.T @ mat + 0.004 * np.eye(16), mat.sum(axis=0))
    coeff = list(map(int, np.rint(SCALE * c)))
    d = SCALE * (1 << 26)
    r = [
        d - sum(u * v for u, v in zip(y[j : j + 16], coeff)) for j in range(0, 400, 16)
    ]
    return (
        slack * F(sum(x * x for x in coeff), SCALE**2),
        RHO**2 * F(sum(x * x for x in r), d**2),
    )


def proves(a, b, limit=LIMIT):
    # sqrt(a) + sqrt(b) < sqrt(3/2) * limit.
    h = F(3, 2) * limit**2 - a - b
    return h > 0 and h * h > 4 * a * b


def records(trees):
    for i, payload in trees.items():
        stream = io.BytesIO(payload)
        require(int(stream.readline()) == i, "map identifier")

        def visit(name):
            h = stream.readline().split()
            if h[0] == b"S":
                yield from visit(name + "0")
                yield from visit(name + "1")
            else:
                data = stream.read(4 * INTS)
                require(h[0] == b"L" and len(data) == 4 * INTS, "matrix length")
                yield name, int(h[1]), data

        yield from visit(f"{i}_")
        require(not stream.read(), "trailing data")


def verify(trees, lines):
    frame_bound()
    prices = {k: (int(e), int(n)) for k, e, n, _ in lines}
    require(len(prices) == len(lines), "repeated leaf number")
    tested = 0
    for name, tol, data in records(trees):
        eps, n = prices.pop(name)
        require(tol == eps, "leaf tolerance")
        slack = 2 * (U - F(n, 1 << 42))
        if slack <= 0:
            continue
        a, b = calibration(data, slack)
        require(proves(a, b), "inertia on " + name)
        tested += 1
    require(not prices, "spurious leaf")
    print("Inertia verified on", tested, "leaves below cutoff", flush=True)
