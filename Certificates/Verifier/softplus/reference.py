"""Numerical proposals only. The interval checker verifies the resulting data."""

import numpy as np

I, J = np.triu_indices(25, 1)
N = 47


def proposal(P, T, sign=None):
    R = np.cross(np.repeat(P, 2, axis=0), T)
    c = np.sum(P[I] * P[J], axis=1)[:, None]
    r = np.sqrt(2 - 2 * c)
    U = np.zeros((25, 3, 50))
    for k in range(25):
        U[k, :, 2 * k : 2 * k + 2] = T[2 * k : 2 * k + 2].T
    S = U.transpose(0, 2, 1) @ U
    dif = U[I] - U[J]
    l = np.einsum("ni,nij->nj", P[J] - P[I], dif)
    H = (
        l.T @ (3 * l / r**5)
        + np.einsum("ijk,i->jk", S[I] + S[J], 0.5 / r[:, 0])
        - np.einsum("ijk,ijl,i->kl", dif, dif, 1 / r[:, 0] ** 3)
    )
    V0 = np.linalg.svd(R.T, full_matrices=True)[2][3:].T
    E, V = np.linalg.eigh(V0.T @ H @ V0)
    V = V0 @ V
    if sign is not None:
        V[:, :2] = sign.T
    else:
        V *= np.sign(V[0])
    return V, E


def numerics(P, T, V):
    c = np.sum(P[I] * P[J], axis=1)[:, None]
    r = np.sqrt(2 - 2 * c)
    v = np.cross(P[I], P[J]) / np.sqrt(1 - c * c)
    U = np.einsum("nas,nak->nsk", T.reshape(25, 2, 3), V.reshape(25, 2, N))
    Zi = np.einsum("nkj,nk->nj", U[I], np.cross(v, P[I]) + 1j * v) / 2
    Zj = np.einsum("nkj,nk->nj", U[J], np.cross(v, P[J]) + 1j * v) / 2
    return V, Zi, Zj, r, 2 * np.sqrt(1 / r**2 - 0.25)


def gradient(base, z):
    V, Zi, Zj, r, cot = base
    q = (V @ z).reshape(25, 2)
    B = V.reshape(25, 2, N)
    d = 1 + np.sum(q * q, axis=1)[:, None] / 4
    alpha = np.einsum("nk,nkj->nj", q, B) / (4 * d)
    S = (B.transpose(0, 2, 1) @ B) / (4 * d[:, None, :])
    n, m = alpha[I] + alpha[J], alpha[I] - alpha[J]
    Y = (S[I] + S[J]) / 2
    zi, zj = (Zi @ z)[:, None], (Zj @ z)[:, None]
    D = 1 + cot * (zj - zi) + zi * zj
    inv = np.sqrt(d[I] * d[J]) / r / abs(D)
    A = (Zi * (zj - cot) + Zj * (zi + cot)) / D

    def outer(x, y):
        return x[:, :, None] * y[:, None, :]

    B = (outer(Zi, Zj) + outer(Zj, Zi)) / (2 * D[:, None, :])
    F1 = np.sum(inv * (n - A.real), axis=0)
    F2 = np.sum(
        inv[:, None, :]
        * (
            2 * Y
            - outer(m, m)
            + 2 * outer(A.real, A.real)
            - outer(A.imag, A.imag)
            - 2 * B.real
            - outer(n, A.real)
            - outer(A.real, n)
        ),
        axis=0,
    )
    return F1, F2


def solve(base, w):
    if not any(w):
        return np.zeros(N)
    z = np.r_[w, np.zeros(N - 2)]
    for _ in range(12):
        g, H = gradient(base, z)
        if np.linalg.norm(g[2:]) < 1e-12:
            break
        z[2:] -= np.linalg.solve(H[2:, 2:], g[2:])
    return z
