"""Independent, exact verifier of a marked-pair separation bound for N=25."""

from math import comb, factorial
from pathlib import Path
import json
import numpy as np
from flint import fmpq as Q, fmpq_mpoly_ctx, fmpq_mat

N = 25
U = Q(243812760299, 10**9)
r, s, t = fmpq_mpoly_ctx.get(("r", "s", "t")).gens()
a, b = 1 - r * r / 2, 1 - s * s / 2


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def change(n, a, b):
    """Power basis -> degree n Bernstein coefficients on [a,b]."""
    return fmpq_mat(
        [
            [
                sum(
                    comb(j, k) * a ** (j - k) * (b - a) ** k * Q(comb(i, k), comb(n, k))
                    for k in range(min(i, j) + 1)
                )
                for j in range(n + 1)
            ]
            for i in range(n + 1)
        ]
    )


def bernstein(poly, box):
    shape = tuple(int(n) + 1 for n in poly.degrees())
    require(len(box) <= 3 and all(n == 1 for n in shape[len(box) :]), "missing variable range")
    arr = np.zeros(shape, dtype=object)
    for m, c in poly.terms():
        arr[tuple(map(int, m))] = c
    for axis, (lo, hi) in enumerate(box):
        n = shape[axis]
        if n == 1:
            continue
        a = np.moveaxis(arr, axis, 0)
        B = change(n - 1, lo, hi) * fmpq_mat(a.reshape(n, -1).tolist())
        a[:] = np.array(B.entries(), dtype=object).reshape(a.shape)
    return arr


def coefficients(poly, box):
    arr = bernstein(poly, box)
    # Downward rounding to a common fixed-point scale. All subsequent operations
    # are sums of pairs bounded in magnitude by 2^61, followed by floor-halving.
    v = [Q(x) for x in arr.flat]
    shift = 61 - max(int(x.p).bit_length() - int(x.q).bit_length() + 1 for x in v)
    require(shift > 0, "increase fixed-point precision")
    low = np.array([(int(x.p) << shift) // int(x.q) for x in v], dtype=np.int64)
    require(low.min() >= -(2**61) and low.max() <= 2**61, "overflow")
    return low.reshape(arr.shape)


def halve(A, axis):
    A = np.moveaxis(A, axis, 0)
    L, R = np.empty_like(A), np.empty_like(A)
    for i in range(len(A)):
        L[i], R[-1 - i] = A[0], A[-1]
        A = (A[:-1] + A[1:]) >> 1
    return np.moveaxis(L, 0, axis), np.moveaxis(R, 0, axis)


def positive(poly, box):
    A = coefficients(poly, box)
    axes = [i for i in (0, 1) if A.shape[i] > 1]

    def visit(A, depth):
        if A.min() > 0:
            return 1
        require(depth < 50 and axes, "polynomial positivity check failed")
        # No further checks needed for t-layers already strictly positive.
        A = A[:, :, A.min(axis=(0, 1)) <= 0]
        return sum(visit(C, depth + 1) for C in halve(A, axes[depth % len(axes)]))

    return visit(A, 0)


def legendre(h, x):
    P = [1, x]
    for j in range(1, len(h) - 1):
        P.append(((2 * j + 1) * x * P[j] - j * P[j - 1]) / (j + 1))
    return sum(c * p for c, p in zip(h, P))


def minorant(h):
    require(min(h[1:]) >= 0, "negative coefficient")
    H = legendre(h, a)
    positive(1 - r * H, [(0, Q(2))])
    return H


def base(h, n):
    return n * ((n - 1) * h[0] - sum(h[1:])) / 2


def linear_cost(h, lam, lmax, A=(a + b) / 2, B=(a - b) / 2):
    # The kth angular coordinate is the real part of (v+iw)^k,
    # scaled by the kth derivative of P_l(u). P,Q clear square roots.
    P, V = (1 + t) / 2, (1 - t) / 2
    D = P * V - V * A * A - P * B * B
    L, C = [0] * len(h), 0
    idx = [(l, k) for l in range(1, lmax + 1) for k in range(0, l + 1, 2)]
    for (l, k), coef in zip(idx, lam, strict=True):
        require(h[l] > 0, "zero coefficient in square completion")
        norm2 = Q((2 - (k == 0)) * factorial(l - k), factorial(l + k))
        radial = sum(
            Q(
                (-1) ** i * factorial(2 * l - 2 * i),
                2**l * factorial(i) * factorial(l - i) * factorial(l - 2 * i - k),
            )
            * A ** (l - 2 * i - k)
            * P**i
            for i in range((l - k) // 2 + 1)
        )
        angular = sum(
            (-1) ** j * comb(k, 2 * j) * B ** (k - 2 * j) * P ** (k // 2 - j) * D**j
            for j in range(k // 2 + 1)
        )
        L[l] += coef * radial * angular
        C += coef**2 * P**l * V**k / (2 * h[l] * norm2)
    return L, C


def residual(d, w):
    h = [Q(x, 2**40) for x in d["h"]]
    c = Q(d["c"], 2**40)
    require(c >= Q(-1, 2), "force coefficient")
    minorant(h)
    L, C = linear_cost(h, [Q(x, 2**80) for x in d["q"]], d["lmax"])
    B = base(h, N - 2) - C - U + (1 + c * (1 + t)) * (3 * w / 2 - w**3 * (1 - t))
    return r**3 * s**3 * (B + (N - 2) * sum(L)) + (N - 2) * (
        r * r * s * s * (r + s) + c * ((b - t * a) * s**3 + (a - t * b) * r**3)
    )


def check_band(d, lo, nonedge=False):
    require(d["lo"] == lo and lo < d["hi"] < 20000, "band endpoints")
    lo, hi = Q(lo, 10000), Q(d["hi"], 10000)
    R = residual(d, 1 / hi)
    trange = (1 - hi * hi / 2, 1 - lo * lo / 2)
    if not nonedge:
        return positive(R, [(lo, Q(2))] * 2 + [trange])
    # Nonedge hypothesis supplies two exceptional points whose rational
    # scores (D+V^2/10)/(1-3D/2) have nonnegative sum. See README.md.
    require(hi <= Q(925, 1000), "nonedge geometry range")
    mu, delta = Q(d["mu"], 2**40), Q(d["delta"], 2**40)
    require(mu >= 0, "special point multiplier")
    D, V = 2 - 2 * t - r * r - s * s, r * r - s * s
    ordinary = R + 2 * delta * r**3 * s**3
    special = (R - (N - 4) * delta * r**3 * s**3) * (1 - 3 * D / 2) - (N - 2) * mu * (
        D + V * V / 10
    ) * r**3 * s**3
    return (
        positive(ordinary, [(Q(58, 100), Q(2))] * 2 + [trange]),
        positive(special, [(Q(58, 100), Q(104, 100))] * 2 + [trange]),
    )


def check(data):
    h = [Q(x, 2**40) for x in data["initial"]]
    H = minorant(h)
    lo = data["bands"][0]["lo"]
    require(lo > 0, "invalid cutoff")
    positive(1 - r * (H + U - base(h, N)), [(0, Q(lo, 10000))])
    for d in data["bands"]:
        leaves = check_band(d, lo)
        lo = d["hi"]
        print(f"All chords > {lo}/10000 ({leaves} terminal rectangles)", flush=True)
    require(lo >= 5838, "insufficient separation")
    start = 8200
    for d in data["nonedge"]:
        leaves = check_band(d, start, True)
        start = d["hi"]
        print(f"Every chord <= {start}/10000 is an exposed edge {leaves}", flush=True)
    require(start == 9250, "incomplete nonedge intervals")
    return lo


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    check(data)
