"""Stationary energy estimates in the stereographic chart. See README.md."""

import argparse
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tube"))
import centers
import numpy as np
from kernel import (
    A,
    Mat,
    cross,
    dot,
    eye,
    midmat,
    numeric,
    pairs,
    positive,
    require,
    vertices,
)
from lift import J, K, N, block, idx, ij, lift, upper

# All entries are exact thousandths. Each step: stereographic radius,
# quadratic multiplier, cone ratio, square budgets, pairing weight and
# exponent used for the cubic split.
STEPS = {
    0: [
        (202, 120, 1000, 70, 290, 450, 1000),
        (154, 120, 220, 60, 370, 480, 750),
        (125, 0, 0, 40, 450, 500, 700),
    ],
    1: [
        (205, 110, 1100, 90, 270, 445, 1000),
        (160, 100, 250, 70, 365, 480, 750),
        (131, 0, 0, 50, 430, 500, 850),
    ],
    429: [(178, 0, 0, 90, 325, 425, 1000)],
    6066: [(198, 0, 0, 50, 370, 480, 1000)],
}
RADIUS = {0: 200, 1: 203, 429: 177, 6066: 197}
BALL = {0: 124, 1: 130, 429: 177, 6066: 197}
WEAK = {0: 108, 1: 110}
CREDIT = {0: 0, 1: 212, 429: 1880, 6066: 5210}


def derivative(P, T, R, label):
    H = Mat(N, N)
    E = A(0)
    g = [A(0) for _ in J]
    for i, j in pairs:
        c = dot(P[i], P[j])
        w = 1 / (2 - 2 * c).sqrt()
        E += w
        ids = [2 * i, 2 * i + 1, 2 * j, 2 * j + 1]
        l = {a: dot(T[a], P[j if a // 2 == i else i]) for a in ids}
        for a in ids:
            g[a] += w**3 * l[a]
            for b in ids:
                h = -c * int(a == b) if a // 2 == b // 2 else dot(T[a], T[b])
                H[a, b] += w**3 * h + 3 * w**5 * l[a] * l[b]
    if label:
        require(dot(g, g) < A("1e-18"))
        require(E - A(CREDIT[label]) / 2000000 - A("1e-9") > A("243.812760299"))
    else:
        require(dot(g, g) < A("1e-36"))
    positive(eye(3) * 17 - R.transpose() * R)
    h = H + R * R.transpose()
    values, cols = np.linalg.eigh(numeric(h))
    V = midmat(cols * 1.000001)
    L = [A(float(x)) - A(".000001") for x in values]
    M = V.transpose() * h * V
    for a in J:
        M[a, a] -= L[a]
    positive(M)
    positive(V.transpose() * V - eye(N))
    positive(eye(N) * A("1.00001") - V.transpose() * V)
    return g, H, V, L


def weak_axis(V, label):
    # W acts on the exact stereographic coordinates. The test allows either
    # sign and any order of the numerical eigenvectors in the first two slots.
    rows = (HERE / f"axis{label}.txt").read_text().splitlines()
    W = Mat([[A(int(n)) / 10**10 for n in row.split()] for row in rows])
    require(W.nrows() == 2 and W.ncols() == N)
    B = (W * V).tolist()
    C = Mat([row[:2] for row in B])
    positive(C.transpose() * C - eye(2))
    require(sum(v * v for row in B for v in row[2:]) < A("1e-14"))
    positive(eye(2) * A("1.000001") - W * W.transpose())
    return W


def majorant(x, y):
    """Weights of |A|^4, |A|^2 u and u^2 in the order >=6 error."""
    require(x > 0 and y > 0 and x + y < 1 and 2 * y < 1)
    m = 1 / (1 - x)
    h = (1 - 2 * y).sqrt()
    k = (2 - h) / (1 - x - y)
    dk = (2 * y / h + (x + 2 * y) * k) / (1 - x - y)
    v = m + m * m
    dv = x * (m * m + 2 * m**3)
    a = x * x * m * m / 5
    b = (dv - 3 * v + 6 + 6 * x + 4 * x * x) / (5 * x * x)
    d = (dk - 5 * k - x * m * m + 5 * m - y * (dv - 3 * v) + 5 * y * y / 2) / (
        5 * y * y
    )
    require(min(a, b, d) > 0)
    return a, b, d


def rows(P, T, V, g, H, radius, scales):
    U = [block(P, T, V, i) for i in vertices]
    s = [u.transpose() * u for u in U]
    D = Mat(N, N)
    for i, t in enumerate(scales):
        D[i, i] = t
    Ubound = [u * D for u in U]
    S = [lift(v) for v in s]
    S2 = [[A(0) for _ in ij] for _ in vertices]
    lhs, rhs, c1, c2 = [], [], [], []
    for i, j in pairs:
        c = dot(P[i], P[j])
        r = (2 - 2 * c).sqrt()
        vi = Mat([P[j]]) * U[i]
        vj = Mat([P[i]]) * U[j]
        l = vi + vj
        l2 = l.transpose() * l
        m = U[i].transpose() * U[j]
        n = s[i] + s[j]
        z = (m + m.transpose() - n * c) / 2

        # The linear part of the normalized complex spinor determinant.
        v = [a / (1 - c * c).sqrt() for a in cross(P[i], P[j])]
        X = Mat([cross(v, P[j])]) * U[j] - Mat([cross(v, P[i])]) * U[i]
        Y = Mat([v]) * (U[j] - U[i])
        B = Mat(X.tolist() + Y.tolist()) * (1 / (r * r) - A(1) / 4).sqrt()
        Z = B.transpose() * B
        x = radius * upper(B * D)
        y = (radius * upper(Mat(Ubound[i].tolist() + Ubound[j].tolist()))) ** 2 / 8
        a, b, d = majorant(x, y)

        # Third and fourth jets in the tangent-projection chart.
        c1.extend(
            [
                (vi * (-1 / (2 * r**3))).entries(),
                (vj * (-1 / (2 * r**3))).entries(),
                l.entries(),
            ]
        )
        c2.extend([S[j], S[i], lift(z * (3 / r**5) + l2 * (5 / (2 * r**7)))])
        lhs.extend([lift(z), lift(l2), lift(Z), lift(n)])
        rhs.extend(
            [
                lift((z * (3 / (2 * r**5)) + l2 * (A("7.5") / r**7)) / 5),
                lift(l2 * (A("4.375") / r**9) / 5),
                lift(-(Z * a + n * (b / 8)) / r),
                lift(-n * (d / (64 * r))),
            ]
        )
        for h, k, v in [(i, j, vj), (j, i, vi)]:
            W = -(s[h] - s[k]) * (c / (40 * r**3)) - (
                l.transpose() * v + v.transpose() * l
            ) * (3 / (20 * r**5))
            S2[h] = [x + y for x, y in zip(S2[h], lift(W))]

    # The change of chart t_i = tau_i/(1+|tau_i|^2/4) and rotation allowance.
    v, hv = V.tolist(), (H * V).tolist()
    for i in vertices:
        D = Mat(v[2 * i : 2 * i + 2])
        c1.append((Mat([g[2 * i : 2 * i + 2]]) * D * (-A(1) / 4)).entries())
        c2.append(S[i])
        C = D.transpose() * Mat(hv[2 * i : 2 * i + 2])
        correction = -(C + C.transpose()) / 40 - s[i] * (A(".3") * 17 * radius**2 / 16)
        S2[i] = [x + y for x, y in zip(S2[i], lift(correction))]
    return (Mat(c1).transpose() * Mat(c2)) * A(".4"), lhs + S, rhs + S2


def square(C, lhs, rhs, M, radius, lo, hi, weight, exponent):
    gamma = []
    F = [m**exponent for m in M]
    for i in J:
        require(M[i] > A(".002"))
        mu = M[i] * (lo if i < 2 else hi)
        gamma.append(M[i] * A(".49999") - mu)
        row = []
        for h, (j, k) in enumerate(ij):
            a = C[i, h] + C[j, idx[i, k]] + C[k, idx[i, j]]
            row.append(a * F[i] / (F[i] + F[j] + F[k]))
        lhs.append(row)
        rhs.append([-v / (4 * mu) for v in row])
    X = Mat(lhs).transpose()
    lhs.clear()
    Y = Mat(rhs)
    rhs.clear()
    B = X * Y
    del X, Y
    B = (B + B.transpose()) / 2
    out = Mat(K, K)
    for h, (i, j) in enumerate(ij):
        for f in range(h + 1):
            k, l = ij[f]
            v = B[h, f] + B[idx[i, k], idx[j, l]] + B[idx[i, l], idx[j, k]]
            if (i < 2) + (j < 2) + (k < 2) + (l < 2) == 2:
                v *= weight if i < 2 <= j else 1 - 2 * weight
            else:
                v /= 3
            out[h, f] = v
            out[f, h] = v
        out[h, h] += (gamma[i] if i == j else (gamma[i] + gamma[j]) / 4) / (
            radius * radius
        )
    del B
    positive(out)


def verify(label):
    start = time.process_time()
    P, T, R, _, _ = centers.read(label)
    g, H, V, L = derivative(P, T, R, label)
    d = A(RADIUS[label]) / 1000
    bound = d * d / (1 - d * d / 4)
    if label in WEAK:
        weak_axis(V, label)
    scales = [A(1)] * N
    ball = A(BALL[label]) / 1000
    for k, step in enumerate(STEPS[label]):
        radius, nu, ratio, lo, hi, weight, exponent = [A(v) / 1000 for v in step]
        require(bound < radius**2 and radius < 1)
        require(ball**2 / (1 - ball**2 / 4) < radius**2)
        require(0 < lo < A(".49999") and 0 < hi < A(".49999"))
        xi = A(CREDIT[label]) / (10**6 * radius**2)
        metric = L if k == 1 else [A(1)] * N
        penalty = [ratio if i < 2 else -metric[i] for i in J]
        M = [A(".6") * L[i] + xi + nu * penalty[i] for i in J]
        square(
            *rows(P, T, V, g, H, radius, scales), M, radius, lo, hi, weight, exponent
        )
        print(
            f"Label {label}, K={step[0]}/1000 verified, cumulative CPU {time.process_time() - start:.2f}s",
            flush=True,
        )
        if k + 1 < len(STEPS[label]):
            require(nu > 0 and ratio > 0)
            weak = A(WEAK[label]) / 1000 + A("1e-7")
            least = min(metric[2:])
            require(least > 0)
            bound = A("1.00001") * (1 + ratio / least) * weak**2
            if k == 1:
                scales = [1 / (1 - A("1.4") * a).sqrt() for a in penalty]
        else:
            require(step[1] == 0)
    return label


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    parser.add_argument("--label", type=int, choices=STEPS)
    args = parser.parse_args()
    if args.label is not None:
        verify(args.label)
    elif args.jobs == 1:
        for label in STEPS:
            verify(label)
    else:
        from concurrent.futures import ProcessPoolExecutor

        with ProcessPoolExecutor(args.jobs) as pool:
            require(list(pool.map(verify, STEPS)) == list(STEPS))
