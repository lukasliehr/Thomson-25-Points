"""Numerical Gram proposals only. The verifier retains none of these equalities."""

import numpy as np

N = 47
i, j = np.triu_indices(N)
K = len(i)
diag = np.arange(K)
idx = np.empty((N, N), int)
idx[i, j] = idx[j, i] = diag
ik, jl, il, jk = [
    idx[x[:, None], y[None, :]] for x, y in [(i, i), (j, j), (i, j), (j, i)]
]
dm = np.sqrt(1 + (i != j).astype(float))
mask = (i < 2).astype(int) + (j < 2)
weights = np.where(
    mask[:, None] + mask[None, :] == 2, np.where(mask[:, None] == 1, 0.43, 0.14), 1 / 3
)


def sym4(B):
    S = B / dm[:, None] / dm[None, :]
    return (S + S[ik, jl] + S[il, jk]) * dm[:, None] * dm[None, :] / 3


def sym3(B):
    F = (B / dm[None, :])[:, idx]
    F = (F + F.transpose(1, 0, 2) + F.transpose(2, 1, 0)) / 3
    return F[:, i, j] * dm[None, :]


def contraction(B, q):
    return (B[:, i == j] @ q / dm)[idx]


def tensor(Z, q):
    u = Z[i, j] * dm
    W = np.zeros((K, K))
    W[:, i == j] = u[:, None] * q[None, :]
    return sym4((W + W.T) * 0.5)


def project(F, G, q, al):
    C = sym4(F[N:, N:])
    X = F[:N, :N] - al * G - al * contraction(C, q)
    z = al * al / 6
    D = 1 + al**2 + z * ((q @ q) + 2 * q[:, None] ** 2 + 2 * q[None, :] ** 2)
    U = X / D
    U[range(N), range(N)] -= (
        z * q / np.diag(D) * (np.diag(U) @ q) / (1 + z * np.sum(q * q / np.diag(D)))
    )
    Y = F[:N, N:] - sym3(F[:N, N:])
    T = F[N:, N:] - C - al * tensor(U, q)
    return np.block([[U, Y], [Y.T, T]]), -al * U


def neg(A, m):
    v, w = np.linalg.eigh(A)
    v0 = v[0]
    n = v < m
    if n.sum() == 0:
        return v0, np.zeros_like(A)
    return v0, (w[:, n] * (m - v[n])) @ w[:, n].T


def seed(h, c, b, r, al):
    M = 2 * np.diag(h)
    if np.min(M) < 0.00001:
        raise ArithmeticError("nonpositive proposed direction")
    s = M**-0.25
    q = s * s
    L = M**0.78
    F = c[:, idx]
    C = (F + F.transpose(1, 0, 2) + F.transpose(2, 1, 0))[:, i, j]
    A = C * L[:, None] / (L[:, None] + L[i][None, :] + L[j][None, :])
    mu = M * np.where(np.arange(N) < 2, 0.08, 0.24)
    Q = (b + b[ik, jl] + b[il, jk]) * weights
    gamma = 0.5 * M - mu
    Q[diag, diag] += np.where(i == j, gamma[i], (gamma[i] + gamma[j]) / 4) / r**2
    v = dm * s[i] * s[j]
    B12 = A * s[:, None] * v[None, :] * r / (2 * np.sqrt(al))
    B22 = Q * v[:, None] * v[None, :] * r * r
    B11 = (h - np.diag(gamma)) * s[:, None] * s[None, :] / al
    H = np.block([[B11, B12], [B12.T, B22]])
    return (H + H.T) * 0.5, np.diag(gamma * q), q


def optimize(h, c, b, r, maxit=15, al=0.5, lam=1.5, margin=0.0008):
    H, G, q = seed(h, c, b, r, al)
    E = np.zeros_like(H)
    L = np.zeros_like(G)
    for it in range(maxit + 1):
        try:
            np.linalg.cholesky(H - 0.25 * margin * np.eye(len(H)))
            np.linalg.cholesky(G - 0.25 * margin * np.eye(len(G)))
            s = np.sqrt(q)
            scale = np.r_[np.sqrt(al) / s, 1 / (dm * s[i] * s[j])]
            return it, G / s[:, None] / s[None, :], H * scale[:, None] * scale[None, :]
        except np.linalg.LinAlgError:
            pass
        _x, F = neg(H - E, margin)
        _y, Y = neg(G - L, margin)
        A, B = project(F, Y, q, al)
        if it > 5 and np.linalg.norm(A) < 0.007 * np.linalg.norm(E):
            break
        H += lam * A
        G += lam * B
        E = (1 - lam) * E + lam * (F - A)
        L = (1 - lam) * L + lam * (Y - B)
    raise ArithmeticError("failed numerical proposal")
