"""Numerical design of a Delaunay vertex bound, exploratory."""

import os

for v in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "RAYON_NUM_THREADS",
    "OMP_NUM_THREADS",
):
    os.environ[v] = "1"
import numpy as np
from numpy.polynomial.legendre import legvander as LP, legmul, legval, leggauss
import cvxpy as cp

U = 243.812760299
M = 0.795 / np.sqrt(1 - 0.795**2)


def solve(r=0.605, n=1200, H=14, L=8, rest=0.82, d=3):
    R = np.sqrt(4 / r**2 - 1)
    m = R * np.cos(np.pi / d)
    h = m / np.sqrt(1 + m * m)
    a = np.arange(d) * 2 * np.pi / d
    A = np.r_[
        np.array([[0, 0, 1.0]]),
        np.c_[
            np.sqrt(1 - h * h) * np.cos(a),
            np.sqrt(1 - h * h) * np.sin(a),
            np.full(d, h),
        ],
    ]
    cap = LP(A @ A.T, L)
    Mv = cp.Variable(H + 1)
    e = cp.Variable(H)
    b = cp.Variable()
    g = np.linspace(0.58, 2, n)
    l = np.linspace(-1, 0.98, n)
    cons = [LP(1 - g**2 / 2, H) @ Mv <= 1 / g, Mv[1:] >= 0]
    pz = LP(1 - g**2 / 2, H)[:, 1:] @ e + 1 / g
    cons.append(pz[g >= rest] >= b)
    q = cp.Variable(L)
    cons.append(LP(l, L - 1) @ q >= 0)
    T = np.array(
        [np.pad(legmul([h, -1.0], u), (0, L - 1 - i)) for i, u in enumerate(np.eye(L))]
    ).T
    f = T @ q
    cost = 0
    for j in range(1, L + 1):
        Ht = np.array([[1.0, 0.0]] + [[0, 1.0]] * d)
        Q = Ht.T @ cap[:, :, j] @ Ht
        C = np.linalg.cholesky(Q + 1e-10 * np.eye(2)).T
        cost += cp.quad_over_lin(C @ cp.hstack((e[j - 1], f[j])), 2 * Mv[j])
    for j in range(L + 1, H + 1):
        cost += cp.quad_over_lin(e[j - 1], 2 * Mv[j])
    v = (
        (24 - d) * b
        + d * (1 / r + LP([1 - r * r / 2], H)[:, 1:] @ e)[0]
        - 24 * d * f[0]
    )
    obj = 276 * Mv[0] - 12 * cp.sum(Mv[1:]) - cost + v - U
    p = cp.Problem(cp.Maximize(obj), cons)
    result = p.solve(solver=cp.CLARABEL)
    return result, (Mv.value, e.value, b.value, q.value)


def geo(r, b, c):
    B = np.deg2rad(b)
    C = np.deg2rad(c)
    R = np.sqrt(4 / r**2 - 1)
    m1 = R * np.cos(B)
    m2 = R * np.cos(C)
    a1 = 1 / np.sqrt(1 + m1 * m1)
    a2 = 1 / np.sqrt(1 + m2 * m2)
    return m1 * a1, m2 * a2, (m1 * m2 + np.cos(B + C)) * a1 * a2


def value(par, r, b, c, slope=0):
    m, e, z, q = par
    L = len(q)
    h, h1, t = geo(r, b, c)

    def mu(h):
        return np.expand_dims(h, -1) * np.r_[q, 0] + legmul([0, -1.0], q)

    def D(h):
        f = mu(h)
        return -24 * f[..., 0] - np.sum(
            f[..., 1:] * (e[:L] * LP(h, L)[..., 1:] + 0.5 * f[..., 1:]) / m[1 : L + 1],
            axis=-1,
        )

    W = -np.sum(
        mu(h)[..., 1:] * mu(h1)[..., 1:] * LP(t, L)[..., 1:] / m[1 : L + 1], axis=-1
    )
    cost0 = 276 * m[0] - 12 * m[1:].sum() - np.sum(e * e / m[1:]) / 2 + 21 * z - U
    return cost0 + 3 * (
        1 / r
        + LP(1 - r * r / 2, len(e))[..., 1:] @ e
        + 0.5 * (D(h) + D(h1))
        + W
        - slope * (b + c - 120)
    )


if __name__ == "__main__":
    v, (m, e, z, q) = solve(r=0.6085, n=5500, H=13, L=8)
    print("sampled margin", v)
    m[[9, 10]] = e[[8, 9]] = 0
    m[0] -= 1.5e-7
    z -= 2e-6
    q[0] += 2e-7
    for name, row in [("m", m), ("e", np.r_[0, e]), ("q", q), ("z", np.atleast_1d(z))]:
        print(name, np.rint(row * 1e12).astype(int).tolist())
