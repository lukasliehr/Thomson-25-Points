"""Numerical covariance projection, semidefinite majorant and certificate search."""

import os

for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, sys, lzma, argparse
import numpy as np
from scipy.sparse.csgraph import shortest_path
from scipy.optimize import minimize
import scipy.sparse as sp
import scipy.linalg as la
from numpy.polynomial.legendre import legvander

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
n = 25
L = 13
R = 16
U = 243.8127603
IDS = [13002487, 1911, 1320, 59, 60]
catalog = {
    int(i): w
    for group in ("mixed", "high")
    for i, w in [s.split() for s in (ROOT / f"run/{group}_left.txt").read_text().splitlines()]
}


class Graph:
    def __init__(self, index, word=None):
        self.word = word or catalog[index]
        self.index = index
        adj = [[ord(c) - 97 for c in row] for row in self.word.split(",")]
        self.A = np.zeros((n, n), dtype=np.int32)
        for i, ns in enumerate(adj):
            self.A[i, ns] = 1
        self.faces = np.array(
            [
                (i, j, k)
                for i, ns in enumerate(adj)
                for j, k in zip(ns, ns[1:] + ns[:1])
                if i < min(j, k)
            ]
        )
        self.eidx = np.vstack(
            [np.column_stack(np.where(np.triu(M, 1))) for M in (self.A, 1 - self.A)]
        )
        self.loc = np.full((n, n), -1)
        self.i, self.j = self.eidx.T
        self.loc[self.i, self.j] = self.loc[self.j, self.i] = np.arange(300)
        b = np.roll(self.faces, -1, 1)
        c = np.roll(self.faces, -2, 1)
        self.ft = self.loc[b, c]
        self.fs = np.sign(b - c)
        self.dist = shortest_path(self.A)[self.i, self.j].astype(int).clip(1, 5)
        self.lo = np.array([0, 0.5838, 0.925, 1.2, 1.5, 1.75])[self.dist]
        self.hi = np.where(self.dist == 1, 1.175, 2.0)

    def params(self, f):
        v = np.fromfile(f, dtype=np.float64)
        self.Y = v[:5200].reshape(L, n, R)
        self.lam = v[5200:5225]
        self.tr = v[5225:].reshape(69, 5)
        self.Z = self.Y @ self.Y.transpose(0, 2, 1)
        self.W = self.Z[:, self.i, self.j].T
        self.constant = -0.5 * np.sum(self.Y**2) + 2 * np.pi * np.sum(self.lam) - U
        return self

    def score(self, step=0.02, ng=256):
        a = np.r_[0.5838, np.arange(0.590, 1.175, step), 1.175]
        abc = np.stack(np.meshgrid(a, a, a), -1).reshape(-1, 3)
        A = abc * abc
        B = np.roll(A, -1, 1)
        C = np.roll(A, -2, 1)
        keep = (
            4 * B[:, 0] * C[:, 0] - (B[:, 0] + C[:, 0] - A[:, 0]) ** 2
            >= A[:, 0] * B[:, 0] * C[:, 0] / 0.607**2
        )
        abc = abc[keep]
        A = A[keep]
        B = B[keep]
        C = C[keep]
        s = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
        angle = s.sum(1, keepdims=True) - s
        z = abc - 0.75
        feat = np.concatenate(
            [
                0.5 * legvander(1 - A / 2, L)[:, :, 1:].reshape(-1, L * 3),
                angle,
                s,
                5 * s * np.maximum(abc - 0.83, 0),
                5 * s * np.maximum(abc - 1, 0),
                z,
                z * z,
            ],
            1,
        )
        wf = np.concatenate(
            [self.W[self.ft].reshape(-1, L * 3), self.lam[self.faces]]
            + [self.tr[self.ft, j] * (1 if j < 3 else self.fs) for j in range(5)],
            1,
        )
        FS = wf @ feat.T - (0.5 / abc).sum(1)[None, :]
        d = self.lo[69:, None] + np.linspace(0, 1, ng)[None, :] * (self.hi - self.lo)[69:, None]
        NS = np.einsum("ijk,ik->ij", legvander(1 - d * d / 2, L)[:, :, 1:], self.W[69:]) - 1 / d
        return FS, NS, abc, d


def arr(G, a, diag=0):
    out = np.eye(n) * diag
    out[G.i, G.j] = out[G.j, G.i] = a
    return out


def stress(G, mu):
    a, b, t = mu.T
    T = arr(G, t, 1)
    A = arr(G, a)
    A[np.diag_indices(n)] = arr(G, b * 0.5 - a).sum(1)
    return A, T


def primal(id):
    G = Graph(id)
    p = np.fromfile(TMP / f"{id}.mom").reshape(300, 9)
    a, b, t, u, aa, ab, bb, tt, r = p.T
    assert np.max(abs(u - 1)) < 1e-8
    M = np.zeros((300, 3, 3))
    M[:, 0, 0] = aa - a * a
    M[:, 1, 1] = bb - b * b
    M[:, 2, 2] = tt - t * t
    M[:, 0, 1] = M[:, 1, 0] = ab - a * b
    M[:, 0, 2] = M[:, 2, 0] = a - b / 2 - a * t
    M[:, 1, 2] = M[:, 2, 1] = b - r / 2 - b * t
    mu = p[:, :3].copy()
    A, T = stress(G, mu)
    F = A @ T
    np.fill_diagonal(F, 0)
    F[G.i, G.j] += -M[:, 0, 2] + M[:, 1, 2] / 2
    F[G.j, G.i] += -M[:, 0, 2] + M[:, 1, 2] / 2
    return G, F, mu, M


def Hbuild(G):
    i, j, k = np.indices((25, 25, 25)).reshape(3, -1)
    m = (i != j) & (j != k) & (k != i)
    i, j, k = i[m], j[m], k[m]
    e, g = G.loc[i, j], G.loc[i, k]
    return i, j, k, e, g


def parts(G, w, face=False):
    i, j, k, e, g = Hbuild(G)
    keep = ((G.A[i, j] * G.A[i, k] * G.A[j, k]) == 0) if face else np.ones(len(i), bool)
    a = w[i, k] - w[j, k]
    b = -0.5 * w[i, k]
    return i[keep], j[keep], k[keep], e[keep], g[keep], a[keep], b[keep]


def matrix(G, w, face=False):
    i, j, k, e, g, a, b = parts(G, w, face)
    H = np.zeros((900, 900))
    H[3 * e, 3 * g + 2] = a / 2
    H[3 * e + 1, 3 * g + 2] = b / 2
    return H + H.T


def roots(M, epsilon=1e-10):
    t, V = np.linalg.eigh(M)
    t = np.sqrt(np.maximum(t, epsilon))[:, None, :]
    Vt = V.transpose(0, 2, 1)
    return (V * t) @ Vt, (V / t) @ Vt


def apply(S, H):
    # S H S
    H = H.reshape(300, 3, -1)
    M = (S @ H).reshape(900, 900).T.reshape(300, 3, -1)
    return (S @ M).reshape(900, 900)


def blockdiag(X):
    return X.reshape(300, 3, 300, 3)[np.arange(300), :, np.arange(300)]


def normcov(G, M, eps=0.03):
    D = np.array(
        [[0.26, 0.064, 0.043], [0.09, 0.05, 0.11], [0.03, 0.026, 0.13], [0.015, 0.02, 0.1]]
    )
    sd = D[np.clip(G.dist - 1, 0, 3)]
    y = M + np.eye(3)[None] * eps**2 * (sd**2 + np.diagonal(M, axis1=-2, axis2=-1))[:, None, :]
    return y


def polar(X):
    u, s, v = np.linalg.svd(X, full_matrices=False)
    return u @ v


def cost(K, R):
    return np.sum(R * (K @ R))


def Bdual(H, G, its=150, r=18, seed=12, verbose=False):
    K = sp.csr_matrix(H)
    X = polar(np.random.default_rng(seed).standard_normal((300, 3, r))).reshape(-1, r)
    groups = [np.flatnonzero((G.i + G.j) % 25 == g) for g in range(25)]
    chunks = [((3 * idx[:, None] + np.arange(3)[None, :]).ravel()) for idx in groups]
    matrices = [K[idx] for idx in chunks]
    for i in range(its):
        W = X.copy()
        for idx, M in zip(chunks, matrices):
            X[idx] = polar((M @ X).reshape(-1, 3, r)).reshape(-1, r)
        if i % 10 == 0 or i == its - 1:
            val = cost(K, X)
            if verbose:
                print(i, val, np.linalg.norm(X - W))
        if i < its - 12 and i > 1:
            X = polar((X + 0.7 * (X - W)).reshape(-1, 3, r)).reshape(-1, r)
    Y = (K @ X).reshape(300, 3, r)
    B = Y @ X.reshape(300, 3, r).transpose(0, 2, 1)
    B = (B + B.transpose(0, 2, 1)) / 2
    # estimate upper cost by largest generalized eigenvalue
    B += np.eye(3)[None] * np.trace(B, axis1=1, axis2=2)[:, None, None] * 1e-6
    rs, ir = roots(B)
    KK = apply(ir, H)
    rho = la.eigh(KK, subset_by_index=[899, 899], eigvals_only=True, check_finite=False)[0]
    return B * rho, rho, val, X


def univariate(G, w, mu, B):
    # row order a,b,t,1,a²,ab,b²,t²,r,at,bt. at=a-b/2,bt=b-r/2
    H = matrix(G, w)
    r = np.zeros((300, 9))
    v = w[G.i, G.j] + w[G.j, G.i]
    r[:, 1] = -v
    r[:, 8] = v / 4
    h = (H @ mu.ravel()).reshape(300, 3)
    r[:, :3] += 2 * h
    r[:, 3] -= (h * mu).sum(1)
    # B centered quadratic
    B0 = (B @ mu[:, :, None])[:, :, 0]
    r[:, :3] -= 2 * B0
    r[:, 3] += (B0 * mu).sum(1)
    r[:, 4] += B[:, 0, 0]
    r[:, 5] += 2 * B[:, 0, 1]
    r[:, 6] += B[:, 1, 1]
    r[:, 7] += B[:, 2, 2]
    r[:, 0] += 2 * B[:, 0, 2]
    r[:, 1] += -B[:, 0, 2] + 2 * B[:, 1, 2]
    r[:, 8] += -B[:, 1, 2]
    return r


class Moment:
    def __init__(self, id, eps=0.03, r=12):
        self.G, F, mu, M = primal(id)
        self.id = id
        self.mu = mu
        self.M = M
        self.F = F
        self.r = r
        self.S, self.I = roots(normcov(self.G, M, eps))
        self.A0, self.T0 = stress(self.G, mu)
        self.i, self.j = self.G.i, self.G.j
        self.k = np.arange(n)
        self.const = F.copy()
        Z = self.S @ self.S.transpose(0, 2, 1)
        self.const[self.i, self.j] += Z[:, 0, 2] - 0.5 * Z[:, 1, 2]
        self.const[self.j, self.i] += Z[:, 0, 2] - 0.5 * Z[:, 1, 2]

    def eval(self, x, grad=True):
        R = x.reshape(300, 3, self.r)
        LL = R @ R.transpose(0, 2, 1)
        U = np.linalg.inv(np.linalg.cholesky(LL))
        Q = U @ R
        Z = self.S @ Q
        A = np.zeros((self.r, 25, 25))
        T = np.zeros_like(A)
        i, j, k = self.i, self.j, self.k
        A[:, i, j] = A[:, j, i] = Z[:, 0, :].T
        X = Z[:, 1, :].T * 0.5 - Z[:, 0, :].T
        V = np.zeros_like(A)
        V[:, i, j] = V[:, j, i] = X
        A[:, k, k] = V.sum(2)
        T[:, i, j] = T[:, j, i] = Z[:, 2, :].T
        W = self.const + (A @ T).sum(0)
        W[k, k] = 0.0
        if not grad:
            return W, Q
        loss = 0.5 * np.sum(W**2)
        DA = W @ T
        DT = A @ W
        z = 0.5 * (DA[:, i, i] + DA[:, j, j])
        dZ = np.stack(
            [DA[:, i, j] + DA[:, j, i] - 2 * z, z, DT[:, i, j] + DT[:, j, i]], 1
        ).transpose(2, 1, 0)
        dQ = self.S @ dZ
        J = np.tril(dQ @ Q.transpose(0, 2, 1))
        J = J + np.tril(J, -1).transpose(0, 2, 1)
        dR = U.transpose(0, 2, 1) @ (dQ - J @ Q)
        P = LL - np.eye(3)[None]
        reg = 0.0001
        return loss + reg * np.sum(P**2), (dR + 4 * reg * P @ R).ravel()

    def solve(self, iterations=250, verbose=False):
        X = np.random.default_rng(42).standard_normal((300, 3, self.r))
        res = minimize(
            self.eval,
            polar(X).ravel(),
            jac=True,
            method="L-BFGS-B",
            options=dict(maxiter=iterations, maxcor=10, ftol=1e-13),
        )
        W, Q = self.eval(res.x, False)
        print(
            self.id,
            "residual",
            np.linalg.norm(W),
            "raw",
            np.linalg.norm(self.F),
            res.nit,
            flush=True,
        )
        return W

    def build(self, W, its=80, r=14, name="proj"):
        M = matrix(self.G, W)
        K = apply(self.S, M)
        B, rho, val, X = Bdual(K, self.G, its=its, r=r)
        C = self.I @ B @ self.I
        P = univariate(self.G, W, self.mu, C)
        cost0 = (C * self.M).sum()
        gain = (self.F * W).sum()
        print(
            "net",
            self.id,
            gain - cost0,
            "gross",
            gain,
            "cost",
            cost0,
            "rho",
            rho,
            "norm",
            np.linalg.norm(W),
            flush=True,
        )
        tag = TMP / f"{self.id}.{name}"
        np.savez(str(tag) + ".npz", W=W, B=C, mu=self.mu)
        P.tofile(str(tag) + ".P")
        return P


def sample(id, e, cut, ampid, gstep=0.010):
    G = Graph(id)
    p = TMP / f"{id}_{e}_670_{ampid}.fit"
    G.params(p)
    G.hi[e] = cut * 0.001
    F, N, abc, d = G.score(step=gstep, ng=2151)
    F[(G.hi[G.ft][:, None, :] + 1e-10 < abc[None, :, :]).any(2)] = -1e8
    i = F.argmax(1)
    j = N.argmax(1)
    tr = np.rint(abc[i] * 1e6).astype(int)
    r = np.rint(d[np.arange(len(j)), j] * 1e6).astype(int)
    np.savetxt(TMP / f"sample_{id}.txt", np.r_[tr.ravel(), r], fmt="%d")


def write(idx, e, cut, ampid, eps, zero=False):
    tag = TMP / f"{idx}_{e}_{cut}"
    d = np.load(str(tag) + ".opt.npz")
    coeff = np.fromfile(str(tag) + f"_{ampid}.fit")
    amp = 0 if zero else ampid * 1e-6
    W = np.rint(d["W"] * amp * 2**40).astype(np.int64)
    B = np.rint((d["B"] * amp + np.eye(3)[None] * 2**-26) * 2**42).astype(np.int64)
    C = np.rint(d["mu"] * 2**32).astype(np.int64)
    K = np.rint(coeff * 2**22).astype(np.int64)
    assert np.max(abs(K)) < 2**23
    out = TMP / f"test{cut}_{ampid}_{eps}"
    if zero:
        out = Path(str(out) + "_zero")
    with open(out, "w") as f:
        print(idx, catalog[idx], e, cut, eps, file=f)
        for w in W:
            print(*w, file=f)
        for v, b in zip(C, B):
            print(*v, *b[np.tril_indices(3)], file=f)
        print(*K, file=f)
    return out


def solve(i, mode, step, infile, output, price="unused", amp=0):
    edge, hi = (33, 670) if mode == 0 else (0, 1175)
    line = f"{i} {catalog[i]} {infile} {price} {output} {edge} {hi} {amp}\n"
    subprocess.run([TMP / "fit", TMP, str(mode), str(step)], input=line, text=True, check=True)


def branch():
    i = 13002487
    tag = f"{i}_33_670"
    solve(i, 0, 20, f"{i}.seed", tag)
    catalog[tag] = catalog[i]
    c = Moment(tag, eps=0.04)
    W = c.solve(350)
    c.build(W, its=105, r=16, name="opt")
    solve(i, 0, 15, tag + ".fit", tag + "_100", tag + ".opt.P", 0.0001)
    sample(i, 33, 685, 100, 0.010)
    raw = write(i, 33, 670, 100, 24).read_bytes().replace(b" 33 670 24\n", b" 33 685 24\n", 1)
    raw += (TMP / f"sample_{i}.txt").read_bytes()
    (HERE / "proposed.xz").write_bytes(lzma.compress(raw))


def pilot():
    for i in IDS:
        solve(i, 1, 19, f"{i}.seed", str(i))
        m = Moment(i)
        W = m.solve(350)
        m.build(W, its=105, r=16, name="hard")
        for q in [0, 0.000025, 0.0001, 0.00025]:
            solve(i, 2, 19, f"{i}.fit", f"{i}_pilot", f"{i}.hard.P", q)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pilot", action="store_true")
    args = ap.parse_args()
    with TemporaryDirectory() as work:
        TMP = Path(work)
        data = lzma.decompress((HERE / "seeds.xz").read_bytes())
        assert len(data) == len(IDS) * 44560
        for j, i in enumerate(IDS):
            (TMP / f"{i}.seed").write_bytes(data[44560 * j : 44560 * (j + 1)])
        subprocess.run([sys.executable, HERE / "solver.py", TMP / "fit.cpp"], check=True)
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-Ofast",
                "-march=native",
                "-DRANK=16",
                "-I" + str(HERE),
                "-I" + str(ROOT / "cells"),
                TMP / "fit.cpp",
                "-o",
                TMP / "fit",
            ],
            check=True,
        )
        if args.pilot:
            pilot()
        else:
            branch()
