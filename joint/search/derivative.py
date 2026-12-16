"""Optional numerical coefficient search for the derivative shifts."""

import os

for v in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"]:
    os.environ[v] = "1"
from pathlib import Path
import json
import numpy as np
from numpy.polynomial.legendre import Legendre, legvander
import cvxpy as cp

U = 243.812760299
m2 = 0.5838**2


def shape4(u, d, i=1):
    a = np.arcsin(np.sqrt((3 - d / u) / 4))
    R = u / (2 * np.sin(a))
    z = np.sqrt(1 - R * R)
    th = np.array([-3, -1, 1, 3]) * a
    X = np.stack([R * np.cos(th), R * np.sin(th), z * np.ones_like(th)], 1)
    D = np.sqrt(np.clip(2 - 2 * (X @ X.T), 0, 4))
    if i == 0:
        A = np.ones((4, 4))
    if i == 1:
        A = (np.abs(np.arange(4)[None, :] - np.arange(4)[:, None]) == 1).astype(float)
    if i == 2:
        A = np.maximum(0.58, D) ** -3
        np.fill_diagonal(A, 0)
    if i == 3:
        A = np.array([[0, 1, 0.4, 0.4], [0.5, 0, 0.8, 0.25], [0.25, 0.8, 0, 0.5], [0.4, 0.4, 1, 0]])
    V = A @ X
    V -= (V * X).sum(1)[:, None] * X
    V /= np.linalg.norm(V, axis=1)[:, None]
    return X, V


def shapeM(u=0.6, d=1.2):
    X, V = shape4(u, d, 1)
    return X @ X.T


def matrix(d):
    x, y, z, s, t, D = d
    return 1 - np.array([[0, x, t, D], [x, 0, z, s], [t, z, 0, y], [D, s, y, 0]]) / 2


Adj = (np.abs(np.arange(4)[None, :] - np.arange(4)[:, None]) == 1).astype(float)


def matrices(t, b=4, L=8, H=13, ad=Adj):
    R = np.sqrt(np.clip(2 - 2 * t, 0, 4))
    if R.ndim == 2:
        np.fill_diagonal(R, np.inf)
    else:
        R[:, np.arange(b), np.arange(b)] = np.inf
    E = (1 / R).sum(axis=(-1, -2)) / 2
    a = ad - np.eye(b) * np.sum(t * ad, axis=-1)[..., None]
    u = a @ t
    v = u @ np.swapaxes(a, -1, -2)
    W = np.diagonal(v, axis1=-2, axis2=-1)
    FF = (R**-3 * u).sum(axis=-1)
    Ms = []
    for l in range(1, H + 1):
        p = Legendre.basis(l)
        M = p(t)
        if l <= L:
            Q = p.deriv()(t) * u
            K = p.deriv()(t) * v + p.deriv(2)(t) * u * np.swapaxes(u, -1, -2)
            M = np.concatenate(
                [
                    np.concatenate([M, np.swapaxes(Q, -1, -2)], axis=-1),
                    np.concatenate([Q, K], axis=-1),
                ],
                axis=-2,
            )
        Ms.append(M)
    return E, FF, W, Ms


def optimize(T=[shapeM()], lo=0.5838, L=8, H=13, n=121, b=4, vhi=None, verbose=False, ad=Adj):
    N = 25 - b
    g = np.linspace(0, 2, 1201)
    G = legvander(1 - g * g / 2, H)
    h = cp.Variable(H + 1)
    c = cp.Variable(b)
    y = cp.Variable(b)
    coef = cp.Variable(b, nonneg=True)
    cond = [h[1:] >= 1e-8, cp.multiply(G @ h, g) <= 1]
    score = cp.Variable()
    e = cp.Variable((H, b))
    f = cp.Variable((L, b))
    if b == 4:
        cond += [c == c[::-1], e == e[:, ::-1], f == f[:, ::-1], y == y[::-1], coef == coef[::-1]]
    r = np.linspace(lo, 2, n)
    s = 1 - r * r / 2
    Z = legvander(s, H)[:, 1:]
    Y = np.stack([Legendre.basis(l).deriv()(s) for l in range(1, L + 1)], 1)
    base = 1 / r[:, None] + Z @ e - y[None, :]
    F = cp.multiply(
        np.sqrt(1 - s * s)[:, None], Y @ f + (1 / r**3)[:, None] @ cp.reshape(c, (1, b), order="C")
    )
    if vhi is None:
        vhi = np.array([0.64, 0.72, 0.72, 0.64])
    ref = np.array([0.57, 0.48, 0.48, 0.57]) if b == 4 else vhi * 0.9
    for k in [np.zeros(b), vhi]:
        W = (ref**2 + k**2) / (2 * ref)
        # affine bound y - coef*|v| with coef>=0; quadratic upper for |v|
        cond.extend(
            [
                base + cp.multiply(coef, k)[None, :] >= cp.multiply(F, k),
                base + cp.multiply(coef, k)[None, :] >= -cp.multiply(F, k),
            ]
        )
    for t in T:
        E, FF, W, Ms = matrices(t, b, L, H, ad)
        obj = (
            N * (N - 1) * h[0] / 2
            - N * cp.sum(h[1:]) / 2
            + E
            + FF @ c
            + N * (cp.sum(y) - coef @ ((ref**2 + W) / (2 * ref)))
            - U
        )
        for l, M in enumerate(Ms, 1):
            q = cp.hstack([e[l - 1], f[l - 1]]) if l <= L else e[l - 1]
            lam, V = np.linalg.eigh(M)
            Lm = np.sqrt(np.maximum(1e-9, lam))[:, None] * V.T
            obj -= cp.quad_over_lin(Lm @ q, h[l]) / 2
        cond.append(score <= obj)
    prob = cp.Problem(cp.Maximize(score), cond)
    prob.solve(solver="CLARABEL", tol_gap_rel=1e-8, tol_gap_abs=1e-8, tol_feas=1e-8)
    if verbose:
        print(c.value, coef.value, y.value, prob.value)
    return dict(
        h=h.value,
        c=c.value,
        e=e.value,
        f=f.value,
        y=y.value,
        coef=coef.value,
        ref=ref,
        vhi=vhi,
        ad=ad,
    )


def reduce_rows(u, n=200001):
    lo = 0.5838
    r = np.linspace(lo, 2, n)
    t = 1 - r * r / 2
    h = u["h"].copy()
    gap = 1 / r - legvander(t, len(h) - 1) @ h
    h[0] += np.min(gap) - 1e-8
    e = u["e"]
    f = u["f"]
    c = u["c"]
    vhi = u["vhi"]
    W = np.stack([Legendre.basis(l).deriv()(t) for l in range(1, len(f) + 1)], 1)
    g = (
        1 / r[:, None]
        + legvander(t, len(e))[:, 1:] @ e
        - np.abs(W @ f + c[None, :] / r[:, None] ** 3) * np.sqrt(1 - t * t)[:, None] * vhi
    )
    y = g.min(0) - 1e-8
    print("gap", gap.min(), y - u["y"], vhi)
    vals = dict(h=h, c=c, e=e, f=f, y=y)
    data = {k: np.rint(d * 2**48).astype(np.int64).tolist() for k, d in vals.items()}
    u.update(h=h, y=y, coef=np.zeros(len(y)))
    return data


def make(T=None, n=401, L=8, H=13, b=4, vhi=None, ad=None):
    if T is None:
        T = [shapeM()]
    if vhi is None:
        vhi = np.array([0.61, 0.67, 0.67, 0.61])
    if ad is None:
        ad = Adj
    u = optimize(T=T, n=n, L=L, H=H, vhi=vhi, ad=ad, b=b, verbose=True)
    return u, reduce_rows(u)


if __name__ == "__main__":
    _, row = make()
    Path(__file__).with_name("proposed_path.json").write_text(json.dumps(row, indent=2))
    t = 1 - 1.29 / 6
    _, row = make(
        T=[np.eye(3) * (1 - t) + t * np.ones((3, 3))],
        vhi=np.full(3, 1.155),
        ad=np.ones((3, 3)) - np.eye(3),
        b=3,
        n=321,
    )
    Path(__file__).with_name("proposed_triangle.json").write_text(json.dumps(row, indent=2))
