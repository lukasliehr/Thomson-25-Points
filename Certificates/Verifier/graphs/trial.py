"""Numerical diagnostics only. Fit each degree-5/6 combinatorics in coordinates."""

import os

for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
from scipy.optimize import minimize
from census import words
from pathlib import Path
import sys

n = 25


def fit(word, release=False):
    adj = [[ord(c) - 97 for c in row] for row in word.split(",")]
    M = np.zeros((n, n))
    for i, ns in enumerate(adj):
        M[i, ns] = 1
    deg = M.sum(axis=1)
    H = np.eye(n) - M / np.sqrt(deg[:, None] * deg[None, :])
    X = np.linalg.eigh(H)[1][:, 1:4].copy()
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    i, j, k, l = np.array(
        [
            (u, v, ns[h - 1], ns[(h + 1) % len(ns)])
            for u, ns in enumerate(adj)
            for h, v in enumerate(ns)
            if u < v
        ]
    ).T
    if np.sum((np.cross(X[j], X[k]) * X[i])) < 0:
        X *= -1

    def fun(t, c):
        p = t.reshape(n, 3)
        r = np.linalg.norm(p, axis=1, keepdims=True)
        p = p / r
        delta = p[:, None] - p[None, :]
        D = np.linalg.norm(delta, axis=2)
        np.fill_diagonal(D, np.inf)
        g = np.einsum("ij,ijk->ik", -1 / D**3, delta)
        e = 0.5 * (1 / D).sum()
        if c:
            a, b, d = p[j] - p[i], p[k] - p[i], p[l] - p[i]
            w = np.cross(a, b)
            loss = (w * d).sum(axis=1).clip(min=0)
            e += c * (loss @ loss) / 2
            y = c * loss[:, None]
            u, v, z = y * np.cross(b, d), y * np.cross(d, a), y * w
            np.add.at(g, i, -u - v - z)
            for s, o in [(j, u), (k, v), (l, z)]:
                np.add.at(g, s, o)
        return e, ((g - (g * p).sum(axis=1, keepdims=True) * p) / r).ravel()

    def opt(x, c, lim):
        res = minimize(
            fun,
            x.ravel(),
            args=(c,),
            method="L-BFGS-B",
            jac=True,
            options=dict(ftol=1e-14, gtol=1e-8, maxiter=lim, maxcor=30),
        )
        p = res.x.reshape(n, 3)
        return p / np.linalg.norm(p, axis=1, keepdims=True)

    y = X
    for c, lim in [(1, 240), (100, 300), (20000, 450)]:
        y = opt(y, c, lim)
    V = (np.cross(y[j] - y[i], y[k] - y[i]) * (y[l] - y[i])).sum(axis=1)
    assert np.min(np.sum(np.cross(y[j], y[k]) * y[i], axis=1)) > 0
    z = opt(y, 0, 1800)
    return fun(y, 0)[0], V.max(), (V > -0.0002).sum(), fun(z, 0)[0], z if release else y


if __name__ == "__main__":
    data = words()
    for i in list(data)[int(sys.argv[1]) :: int(sys.argv[2])]:
        e, v, k, f, y = fit(data[i])
        print(i, "%.11f" % e, "%.8f" % v, k, "%.11f" % f, flush=True)
