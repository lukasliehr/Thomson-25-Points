"""Verified projected comparisons for stationary spherical charges."""

import ctypes
import os
import subprocess
import sys
import time
from functools import lru_cache
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from arcglobal import fit, series
from arcglobal.fit import K, N
from arcglobal.nearest import normals
from softplus.proof import (
    A,
    Mat,
    a_norm,
    base,
    dot,
    encode,
    eye,
    numeric,
    pairs,
    positive,
    require,
    tail,
)
from softplus.reference import gradient, solve


def build(root):
    lib = Path(root) / "lift.so"
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-march=native",
            "-fno-fast-math",
            "-ffp-contract=off",
            "-fPIC",
            "-shared",
            str(HERE / "lift.cpp"),
            "-o",
            str(lib),
        ],
        check=True,
        env={**os.environ, "TMPDIR": str(root)},
    )
    return lib


@lru_cache(maxsize=1)
def kernel(path):
    so = ctypes.CDLL(str(path))
    for f, n in [(so.polynomials, 5), (so.correct, 10), (so.residual, 3)]:
        f.argtypes = [ctypes.c_void_p] * n
        f.restype = ctypes.c_int
    return so


def run(f, args, size):
    require([a.size for a in args] == size)
    require(all(a.dtype == np.float64 and a.flags.c_contiguous for a in args))
    require(f(*(a.ctypes.data for a in args)) == 1, "array verification")


def gram(path, H, radius, edges, iterlim=16, al=0.5, lam=1.5):
    so = kernel(path)
    c = np.empty((N, K))
    cr = np.empty_like(c)
    q = np.empty((K, K))
    qr = np.empty_like(q)
    run(
        so.polynomials,
        [edges, c, cr, q, qr],
        [600 * (8 * N + 8), N * K, N * K, K * K, K * K],
    )
    it, gamma, guess = fit.optimize(
        numeric(H), c, q, float(radius), maxit=iterlim, al=al, lam=lam
    )
    gamma = np.ascontiguousarray(np.tril(gamma) + np.tril(gamma, -1).T)
    guess = np.ascontiguousarray(guess)
    require(gamma.shape == (N, N) and guess.shape == (N + K, N + K))
    positive(Mat(gamma.tolist()))
    t = (N + K) ** 2
    out = np.empty_like(guess)
    errors = np.empty_like(guess)
    run(
        so.correct,
        [
            encode(H.entries()),
            encode([radius]),
            c,
            cr,
            q,
            qr,
            gamma,
            guess,
            out,
            errors,
        ],
        [2 * N * N, 2, N * K, N * K, K * K, K * K, N * N, t, t, t],
    )
    L = np.ascontiguousarray(np.linalg.cholesky(out - 0.000002 * np.eye(N + K)).T)
    run(so.residual, [out, errors, L], [t, t, t])
    return it


def norm4(B):
    G = B * B.transpose()
    u = A(float(np.linalg.norm(numeric(B), 2))) + A(".00002")
    positive(eye(4) * (u * u) - G)
    return u


def getrows(records, V, radius, scales):
    V = V.tolist()
    M = Mat(N, N)
    for i, b in enumerate(scales):
        M[i, i] = b
    edges = []
    for ids, L, di, dj, D, inv, r in records:
        raw = Mat([V[k] for k in ids])
        U = L * raw
        B = Mat(U.tolist()[4:6])
        x = radius * min(a_norm(B).upper(), a_norm(B * M).upper())
        s = radius * min(A("1.00001").upper(), norm4(raw * M).upper()) / A(8).sqrt()
        psi = (2 * ((di - 1) / di + (dj - 1) / dj)).abs_upper().sqrt()
        d = (di * dj).sqrt()
        c = d / abs(D)
        coeff = series.signed(x, s, psi, c, inv, d)
        if 1 - x - c * s * s > 0 and 1 - 2 * (psi * s + s * s) > 0:
            old = tail(x, s, psi, c)

            def value(t):
                return t[0] + A(".15") * t[1] + A(".025") * t[2]

            if coeff is None or value(old) < value(coeff):
                coeff = old
        require(coeff is not None, "outside signed table")
        edges.extend(
            U.entries() + [1 / di, 1 / dj, (1 / D).real, (1 / D).imag, inv, *coeff]
        )
    return encode(edges)


def propose(model, w, tilt):
    if tilt is None:
        return solve(model, w)
    z = np.r_[w, np.zeros(N - 2)]
    gg = np.array(tilt, float)
    for _ in range(15):
        g, H = gradient(model, z)
        if np.linalg.norm(g[2:] + gg) < 1e-12:
            break
        z[2:] -= np.linalg.solve(H[2:, 2:], g[2:] + gg)
    return z


# Evaluate the local jets as in softplus/proof.py, at a possibly tilted trial.
def local(table, w, tilt):
    V, _weights, edges, model = table
    center = propose(model, list(map(float, w)), tilt)
    z = Mat([[x] for x in w] + [[A(float(v))] for v in center[2:]])
    q = (V * z).entries()
    d = [1 + (q[2 * i] * q[2 * i] + q[2 * i + 1] * q[2 * i + 1]) / 4 for i in range(25)]
    E = A(0)
    g = Mat(50, 1)
    H = Mat(50, 50)
    records = []
    for (i, j), (ids, r, cot, ui, uj) in zip(pairs, edges):
        t = [q[k] for k in ids]
        zi, zj = dot(t, ui), dot(t, uj)
        D = 1 + cot * (zj - zi) + zi * zj
        inv = (d[i] * d[j]).sqrt() / r / abs(D)
        B = [(x * (zj - cot) + y * (zi + cot)) / D for x, y in zip(ui, uj)]
        a = [x.real for x in B]
        b = [x.imag for x in B]
        n = [q[k] / (4 * d[k // 2]) for k in ids]
        m = n[:2] + [-x for x in n[2:]]
        E += inv
        for h, k in enumerate(ids):
            g[k, 0] += inv * (n[h] - a[h])
            for l, p in enumerate(ids):
                H[k, p] += inv * (
                    int(k == p) / (4 * d[k // 2])
                    - m[h] * m[l]
                    + 2 * a[h] * a[l]
                    - b[h] * b[l]
                    - ((ui[h] * uj[l] + ui[l] * uj[h]) / D).real
                    - n[h] * a[l]
                    - a[h] * n[l]
                )
        L = Mat(
            [
                [part(x) for x in u]
                for u in (ui, uj)
                for part in (lambda x: x.real, lambda x: x.imag)
            ]
            + [a, b, n, m]
        )
        records.append((ids, L, d[i], d[j], D, inv, r))
    return z, E, (V.transpose() * g).entries(), V.transpose() * H * V, records


@lru_cache(maxsize=16)
def load(label, x, y, j=-1, b=0):
    tilt = None if j < 0 else [t * b / 1000 for t in normals(label, j)[0]]
    z, E, g, H, c = local(base(label), [A(x) / 1000, A(y) / 1000], tilt)
    if tilt is not None:
        g = g[:2] + [q + t for q, t in zip(g[2:], tilt)]
    return z, E, g, H, c


def prepare(label, params):
    v, w = params[:2]
    old = params[5]
    K0, beta, eta, prev, scale = [A(q) / 1000 for q in params[2:7]]
    require(0 < K0 < 1 and beta > 0 and eta >= 0 and prev >= 0 and scale >= 0)
    V, weights, *_ = base(label)
    j, c = params[7:]
    require(c >= 0 and ((j < 0 and c == 0) or (j >= 0 and (v or w))))
    z, E, g, H, records = load(label, v, w, j, c)
    m = H * A(".3")
    if v == w == 0:
        require(eta > 0 and scale < 1 and all(v == 0 for v in z.entries()))
        for i in range(N):
            m[i, i] += (eta * beta if i < 2 else -eta * weights[i]) / 2
        if old:
            scales = [
                1 / (1 - scale * (prev if i < 2 else -weights[i]) / prev).sqrt()
                for i in range(N)
            ]
        else:
            scales = [A(1)] * N
        require(
            sum(x * x for x in g).abs_upper() < A("1e-36" if label == 0 else "1e-18")
        )
    else:
        require(beta > eta)
        for i in range(N):
            m[i, i] += ((beta if i < 2 else 0) - eta) / 2
        if old:
            factor = (1 + scale * (prev / K0) ** 2).sqrt()
            scales = [
                factor if i < 2 else factor / (1 + scale * weights[i]).sqrt()
                for i in range(N)
            ]
        else:
            scales = [A(1)] * N
    m -= eye(N) * A("1e-8")
    require(sum(x * x for x in g[2:]).abs_upper() < A("1e-18"))
    rows = getrows(records, V, K0, scales)
    ds = sum(x * x for x in z.entries()[2:]).abs_upper().sqrt()
    hs = sum(a * x * x for a, x in zip(weights[2:], z.entries()[2:])).abs_upper().sqrt()
    return (m, K0, rows), (E, g[:2], ds, hs, weights, z)


def certify(path, label, params, verbose=True):
    start = time.process_time()
    arguments, results = prepare(label, params)
    it = gram(path, *arguments)
    if verbose:
        print(
            "verified",
            label,
            *params,
            it,
            round(time.process_time() - start, 3),
            flush=True,
        )
    return results
