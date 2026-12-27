"""Generate new quartic witnesses from old ones, without solving another large SDP.

These are floating point *proposals*. Validate every returned certificate with wide.check.Shell.prove.
Run --test with an already built wide/certify.cpp shared object to inspect their value at target points.
"""

import argparse
import ctypes
import itertools
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from wide import check
from wide.chart import lines
from bridge.shells.symmetry import SIGNS, check_weights, reflected

T, N, D = check.T, check.N, 40
U, V = np.triu_indices(47)
I = np.r_[0, 1 + np.arange(7), 48 + np.nonzero(V < 7)[0]]  # 36 weak monomials
J = np.r_[1 + np.arange(7, 47), 48 + np.nonzero((U < 7) & (V >= 7))[0]]  # 320 terms s, w*s
L = 48 + np.nonzero(U >= 7)[0]  # 820 terms s*s
IJ = np.r_[I, J]
SCALE = check.UNIT * np.r_[check.HEAD, np.full(N, 0.7071), 1 / check.DM]
PAIRS = list(itertools.combinations_with_replacement(range(7), 2))
CENTER = [
    np.array([.2066, .1974, -.1319, .3124, -.0571, .1471, .0081]),
    np.array([.1805, .1010, -.2375, .1235, -.2062, .1115, .1558]),
    np.array([.1644, -.2030, .0768, .3105, .0243, .1491, -.0059]),
]
# Seed indices in the original xz files, paired with a center, signed symmetry and number of dual updates.
SEEDS = {
    0: {16: (0, 1, 1), 19: (0, -1, 1), 8: (0, 1, 1),
        1: (1, -1, 3), 33: (1, 1, 1), 56: (1, 1, 3), 44: (1, -1, 1)},
    1: {21: (2, 1, 4), 31: (2, -1, 4), 24: (2, -1, 2)},
}


def assemble(shell, X, G, mu, multipliers):
    """Use the corrected Gram matrix midpoint. The pure constant never enters this matrix."""
    a = check.A
    lin = [a(".8") * x for x in shell.gradient]
    for j, lam in multipliers:
        plane = lines(shell.l)[j]
        lin = [x + a(float(lam)) * y for x, y in zip(lin, plane[0] + plane[1])]
    M = np.ascontiguousarray(SCALE[:, None] * X * SCALE)
    out = np.empty_like(M)
    err = np.empty_like(M)
    q = np.empty(17**4)
    qe = np.empty_like(q)
    before = [shell.sigma, check.encode([a(0)]), check.encode(lin),
              check.encode((shell.hessian * a(".3")).entries()), shell.C, shell.Cr, shell.Q, shell.Qr]
    after = [shell.d, np.ascontiguousarray(G * check.UNIT**2), M, out, err, q, qe]
    ok = shell.so.assemble(7, *map(check.pointer, before), ctypes.c_double(mu), *map(check.pointer, after))
    check.require(ok == 1, "proposal assembly")
    return out


def translation(t):
    """W(t + u) = T(t) [1, u, u_i u_j]. Here t_i=2 w_i/sigma_i."""
    P = np.eye(36)
    P[1:8, 0] = t
    P[1:8] *= .5
    for k, (i, j) in enumerate(PAIRS, 8):
        P[k, 0] = t[i] * t[j]
        P[k, 1+i] += t[j]
        P[k, 1+j] += t[i]
        P[k] *= .25 if i == j else .5
    return P


def quadratic_terms(H, B, F, change):
    """Best quadratic coefficients in the H^-1 metric, preserving the product with B(t+u)."""
    triples = list(itertools.combinations_with_replacement(range(7), 3))
    # The 28 quadratic and 84 cubic coefficient identities are vector equations of dimension 40.
    # A local coefficient vector v multiplies [I,tI] and the seven derivatives of that matrix.
    ids = [[p] + [28 + triples.index(tuple(sorted((*ij, k)))) for k in range(7)]
           for p, ij in enumerate(PAIRS)]
    E = np.eye(8*D)
    E[:D] = B.T
    normal = E @ H @ E.T
    m = 28 + len(triples)
    gram = np.zeros((m, D, m, D))
    rhs = np.zeros((m, D))
    for p, ((i, j), groups) in enumerate(zip(PAIRS, ids)):
        target = (E @ F[:, p+8]).reshape(8, D)
        # New minus old linear coefficient crossed with dB/du_j, and vice versa.
        target[0] -= change[1+j, :, 1+i]
        if i != j:
            target[0] -= change[1+i, :, 1+j]
        rhs[groups] += target
        w = np.array(groups)
        gram[w[:, None], :, w[None, :], :] += normal.reshape(8, D, 8, D).transpose(0, 2, 1, 3)
    sol = np.linalg.solve(gram.reshape(m*D, m*D), rhs.ravel()).reshape(m, D)
    return H @ E.T @ sol[np.array(ids)].reshape(28, 8*D).T


def moments(M, w, sigma, count):
    """Fit a PSD multiplier for the relaxed constraint h >= xx' at a fixed weak position."""
    t = 2*w / sigma[:7]
    W = translation(t)[:, 0]
    B = np.kron(np.r_[1, t][:, None], np.eye(D))
    right = np.column_stack((M[np.ix_(L, I)] @ W, M[np.ix_(L, J)] @ B))
    inv = np.linalg.inv(M[np.ix_(L, L)])
    R = inv @ right
    U = B.T @ (M[np.ix_(J, J)] @ B - M[np.ix_(J, L)] @ R[:, 1:])
    b = B.T @ (M[np.ix_(J, I)] @ W - M[np.ix_(J, L)] @ R[:, 0])
    ids = np.triu_indices(D)

    def value(A):
        d = A[ids]
        half = .5 * (inv @ d)
        lin = b + .5 * R[:, 1:].T @ d
        x = -np.linalg.solve(U + A, lin)
        h = half - R[:, 0] - R[:, 1:] @ x
        Q = np.zeros_like(A)
        Q[ids] = .5*h
        return x @ lin + d @ (R[:, 0] - .5*half), np.outer(x, x) - Q - Q.T

    A = T1 = np.zeros((D, D))
    step = .0001
    for k in range(count):
        v, g = value(T1)
        step *= 1.1
        for _ in range(25):
            eig, V = np.linalg.eigh(T1 + step*g)
            U1 = (V * np.maximum(eig, 0.)) @ V.T
            d = U1 - T1
            if value(U1)[0] >= v + (d*g).sum() - .5*(d*d).sum()/step - 1e-14:
                break
            step *= .5
        T1 = U1 + (k/(k+3))*(U1-A)
        A = U1
    M[np.ix_(J[:D], J[:D])] += A
    M[0, L] -= .5 * A[ids]
    M[L, 0] = M[0, L]


def propose(shell, cert, w, updates=1, radius=0., steps=0, cap=.49):
    """A proposal that is tight at w before dropping its stiff mixed terms."""
    X, G, mu, multipliers = cert
    M = assemble(shell, *cert)
    if cap < .49:
        scale = (cap/.49)**2
        M[1:N+1, 1:N+1] += G * (1.-scale) * check.UNIT**2
        G = G * scale
    if radius > 0.:
        # Add (1-d.y^2) eta (v.y_w)^2 to the ball multiplier.
        # The mixed part can be written entirely on the ws,ws block.
        y = w / shell.sigma[:7]
        v = y / (y @ y)
        change = radius * cap**2 * np.outer(v, v)
        G = G.copy()
        G[:7, :7] += change / check.UNIT**2
        M[np.ix_(J[D:], J[D:])] += .25 * np.kron(change, np.diag((shell.sigma[7:]/cap)**2))
    M.flat[::T+1] -= 2e-8
    if steps:
        moments(M, w, shell.sigma, steps)
    block = M[np.ix_(L, IJ)]
    S = M[np.ix_(IJ, IJ)] - block.T @ np.linalg.solve(M[np.ix_(L, L)], block)
    S = .5 * (S + S.T)
    A, R, H = S[:36, :36], S[36:, :36].copy(), S[36:, 36:]
    t = 2*w / shell.sigma[:7]
    P = translation(t)
    B = np.kron(np.r_[1, t][:, None], np.eye(D))
    K = B.T @ H @ B
    # Coordinate ascent on nonnegative line multipliers. Each update maximizes the fixed-t Schur bound.
    a, n, b = zip(*lines(shell.l))
    n = np.asarray(n, float) * shell.sigma[7:]
    d = np.asarray(a, float) @ w - np.asarray(b, float)
    lam = np.zeros(len(b))
    for j, val in multipliers:
        lam[j] += val
    den = (n * np.linalg.solve(K, n.T).T).sum(1)
    for _ in range(updates):
        minimizer = -np.linalg.solve(K, B.T @ R @ P[:, 0])
        distance = d + n @ minimizer
        step = np.clip(2*distance / den, -lam, min(1., 4.9-lam.sum()))
        j = np.argmax(step * (distance - .25 * step * den))
        lam[j] += step[j]
        R[:D, 0] += .5 * step[j] * n[j]
    # Choose the free lift F(u) of B(t+u)' R W(t+u). At the origin F and its derivatives
    # interpolate the pointwise minimizer H B (B' H B)^-1 B' R W.
    F = R @ P
    linear = np.empty((8*D, 8))
    HB = H @ B
    x = np.linalg.solve(K, B.T @ F[:, 0])
    linear[:, 0] = HB @ x
    for i in range(1, 8):
        Hi = H[:, D*i:D*(i+1)]
        rhs = (F[:, 0] - linear[:, 0])[D*i:D*(i+1)] + B.T @ (F[:, i] - Hi @ x)
        linear[:, i] = Hi @ x + HB @ np.linalg.solve(K, rhs)
    change = (linear - F[:, :8]).reshape(8, D, 8)
    quad = quadratic_terms(H, B, F, change)
    Z = np.column_stack((linear, quad)) @ np.linalg.inv(P)
    M[np.ix_(J, I)] += Z - S[36:, :36]
    M[np.ix_(I, J)] = M[np.ix_(J, I)].T
    M[np.ix_(I, I)] += Z.T @ np.linalg.solve(H, Z) - A
    M.flat[::T+1] += 2e-8
    tilted = [(j, float(v)) for j, v in enumerate(lam) if v > 0]
    return np.ascontiguousarray(M / SCALE[:, None] / SCALE), G, mu, tilted


def target(label, seed):
    c, direction, updates = SEEDS[label][seed]
    return CENTER[c] * (1 if direction > 0 else np.array(SIGNS[label])), updates


def extra(shell, seed, cert):
    """Use with enumerate(wide.check.stored(label, 1))."""
    if seed in SEEDS[shell.l]:
        point, updates = target(shell.l, seed)
        yield propose(shell, cert, point, updates)


def test(label, so):
    shell = check.Shell(label, 1, so)
    for seed, cert in enumerate(check.stored(label, 1)):
        for new in extra(shell, seed, cert):
            check_weights(*new[2:])
            q = shell.prove(*new)
            z, _ = target(label, seed)
            q0 = reflected([q], SIGNS[label])[0]
            print(label, seed, "proved, folded value", sum(v * np.prod([z[i]/.49 for i in k]) for k, v in q0.items()),
                  "coefficient sum", sum(map(abs, q.values())), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", type=Path, required=True, help="already built wide/certify.cpp shared object")
    parser.add_argument("--label", type=int, choices=[0, 1], action="append")
    args = parser.parse_args()
    for label in args.label or (0, 1):
        test(label, ctypes.CDLL(str(args.test.resolve())))
