"""Experimental pair and opposite-vertex inequalities. Numerical search only."""

import os

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"
import argparse
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import legvander
from scipy.optimize import minimize, linprog
from scipy.sparse.csgraph import shortest_path
from census import words

L, RANK, N = 7, 9, 25
U = 243.8127603
LO, NON, CAP = 0.5838, 0.925, 0.607
R = N * L * RANK
PAIRS = 7 * 69


def P(d):
    return legvander(1 - d * d / 2, L)[..., 1:]


def initialize():
    d = np.linspace(0.45, 2, 621)
    result = linprog(
        np.r_[-300, np.ones(L) * 12.5],
        A_ub=np.c_[np.ones(len(d)), P(d)],
        b_ub=1 / d,
        bounds=[(None, None)] + [(0, None)] * L,
    )
    start = np.random.default_rng(42).standard_normal((L, N, RANK)) * 0.012
    start[:, :, 0] = np.sqrt(result.x[1:])[:, None]
    scale = np.ones((L, 1, RANK))
    scale[:, :, 0] = np.minimum(1, 0.035 / np.maximum(np.sqrt(result.x[1:]), 1e-4))[
        :, None
    ]
    return np.r_[(start / scale).ravel(), np.zeros(1 + N + PAIRS)], scale


def grid(step, coarse=0, validate=False, sharp=False):
    """Triangle restrictions and Delaunay/consistency terms, ordered by side."""
    d = np.unique(np.r_[np.arange(LO, 1.175, step), 1.175])
    inds = np.indices([len(d)] * 3).reshape(3, -1).T
    abc = d[inds]
    a, b, c = abc.T
    sin2 = 1 - ((b * b + c * c - a * a) / (2 * b * c)) ** 2
    keep = a * a <= (2 * CAP) ** 2 * sin2
    abc, inds = abc[keep], inds[keep]
    if validate:
        # Project near-boundary samples to R=CAP. Additional validation only.
        r = a[keep] / (2 * np.sqrt(sin2[keep]))
        abc = np.vstack((abc, abc[r > 0.596] * (CAP / r[r > 0.596, None])))
    A, B, C = (abc**2, np.roll(abc**2, -1, axis=1), np.roll(abc**2, 1, axis=1))
    s = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
    angle = s.sum(axis=1)[:, None] - s
    z = abc - 0.75
    normal = np.sqrt((4 * B * C - (B + C - A) ** 2 - A * B * C) / (A * (4 - A)))
    bisector = (4 - B - C) / (2 * np.sqrt(4 - A))
    feature = np.c_[
        0.5 * P(abc).reshape(len(abc), 3 * L),
        angle,
        s,
        5 * s * np.maximum(abc - 0.83, 0),
        5 * s * np.maximum(abc - 1, 0),
        z,
        z * z,
        -normal,
        -bisector,
    ]
    base = np.where(np.all(inds % coarse == 0, axis=1))[0] if coarse else None
    lo = (
        np.array([NON, 1.45, 1.75]) if sharp else np.sqrt(NON**2 + np.arange(3) * LO**2)
    )
    hi = np.array([1.75, 2.0, 2.0]) if sharp else np.full(3, 2.0)
    d = np.linspace(NON, 2, 1076 if validate else 110)
    d = np.unique(np.r_[d, lo, hi])
    ff = np.where((d >= lo[:, None]) & (d <= hi[:, None]), 1 / d, 100000.0)
    return (
        feature,
        0.5 * (1 / abc).sum(axis=1),
        base,
        np.c_[P(d), d, np.sqrt(4 - d * d)],
        ff,
    )


def softmax(w, sigma):
    h = w.max(axis=1)
    t = np.exp(np.maximum((w - h[:, None]) / sigma, -60))
    u = t.sum(axis=1)
    return h.sum() + sigma * np.log(u).sum(), t / u[:, None]


class Dual:
    def __init__(self, word, scale):
        self.word, self.scale = word, scale
        adj = [[ord(x) - 97 for x in t] for t in word.split(",")]
        self.F = np.array(
            [
                (i, j, k)
                for i, a in enumerate(adj)
                for j, k in zip(a, a[1:] + a[:1])
                if i < min(j, k)
            ]
        )
        a, b = self.F[:, [1, 2, 0]], self.F[:, [2, 0, 1]]
        edges = np.full((N, N), -1)
        edges[a, b] = 0
        self.edge = np.where(np.triu(edges == 0, 1))
        self.other = np.where(np.triu(edges != 0, 1))
        self.dist = (
            shortest_path((edges == 0).astype(float), directed=False)[self.other]
            .astype(int)
            .clip(2, 4)
            - 2
        )
        edges[self.edge] = np.arange(69)
        edges[(self.edge[1], self.edge[0])] = np.arange(69)
        self.id = edges[a, b]
        self.sign = np.sign(a - b)
        self.bounds = (
            [(None, None)] * (R + 1 + N)
            + [(0, None)] * (3 * 69)
            + [(None, None)] * (2 * 69)
            + [(0, None)] * (2 * 69)
        )
        pairs = np.full((25, 25), -1)
        pairs[self.other] = np.arange(231)
        occ = np.argsort(self.id.ravel()).reshape(69, 2)
        q, r = np.sort(self.F.ravel()[occ], axis=1).T
        self.opp = pairs[q, r]
        assert min(self.opp) >= 0

    def decode(self, x):
        return (
            x[:R].reshape(L, N, RANK) * self.scale,
            0.04 * x[R + 1 : R + N + 1] + 0.12 * x[R],
            0.08 * x[R + N + 1 :].reshape(7, 69),
        )

    def score(self, x, grid, sigma=0, active=None, select=0):
        Y, lam, m = self.decode(x)
        A = Y @ Y.transpose(0, 2, 1)
        i, j = self.edge
        h, k = self.other
        Q = m[:, self.id]
        Q[3:5] *= self.sign[None]
        rows = np.c_[
            A[:, i, j].T[self.id].reshape(46, 3 * L),
            lam[self.F],
            Q.transpose(1, 0, 2).reshape(46, -1),
        ]
        T, F, _, B, ff = grid
        if active is not None:
            T, F = active
            w = (T @ rows[:, :, None])[:, :, 0] - F
        else:
            w = rows @ T.T - F
        if select:
            return np.argpartition(w, -select, axis=1)[:, -select:]
        opp = np.zeros((231, 2))
        np.add.at(opp, self.opp, m[5:].T)
        v = np.c_[A[:, h, k].T, opp] @ B.T - ff[self.dist]
        loss = 0.5 * np.trace(A, axis1=1, axis2=2).sum() - 2 * np.pi * lam.sum()
        if not sigma:
            return -(loss + w.max(axis=1).sum() + v.max(axis=1).sum()) - U
        obs, sw = softmax(w, sigma)
        others, sv = softmax(v, sigma)
        D = sw @ T if active is None else (sw[:, None, :] @ T)[:, 0, :]
        G = np.zeros((69, L))
        np.add.at(G, self.id, D[:, : 3 * L].reshape(46, 3, L))
        grad = np.zeros_like(A)
        grad[:, np.arange(N), np.arange(N)] = 1
        grad[:, i, j] = grad[:, j, i] = G.T
        V = sv @ B
        grad[:, h, k] = grad[:, k, h] = V[:, :L].T
        dl = (
            np.bincount(self.F.ravel(), weights=D[:, 3 * L : 3 * L + 3].ravel())
            - 2 * np.pi
        )
        z = D[:, 3 * L + 3 :].reshape(46, 7, 3).transpose(1, 0, 2)
        z[3:5] *= self.sign[None]
        dm = np.array([np.bincount(self.id.ravel(), weights=w.ravel()) for w in z])
        dm[5:] += V[self.opp, L:].T
        return loss + obs + others, np.r_[
            ((grad @ Y) * self.scale).ravel(),
            0.12 * dl.sum(),
            0.04 * dl,
            0.08 * dm.ravel(),
        ]

    def fit(self, x, grid, steps):
        T, F, base, _, _ = grid
        active = None
        if base is not None:
            chosen = np.broadcast_to(base, (46, len(base)))
        for sigma, n in steps:
            if base is not None:
                chosen = np.c_[chosen, self.score(x, grid, select=18)]
                active = T[chosen], F[chosen]
            res = minimize(
                self.score,
                x,
                jac=True,
                method="L-BFGS-B",
                args=(grid, sigma, active),
                bounds=self.bounds,
                options=dict(maxiter=n, maxcor=12, ftol=1e-12),
            )
            x = res.x
        return x

    def export(self, x, path, i):
        Y, lam, m = self.decode(x)
        scale = 2**24
        z, l, p = [np.rint(a * scale).astype(int).tolist() for a in (Y, lam, m)]
        data = dict(
            index=i,
            graph=self.word,
            scale=scale,
            Z=z,
            lam=l,
            params=p,
            marked=True,
            experimental_hinge=True,
        )
        path.write_text(json.dumps(data, separators=(",", ":")))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--index", type=int)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--step", type=int, default=1)
    ap.add_argument("--export", type=Path)
    ap.add_argument("--count", type=int)
    ap.add_argument(
        "--sharp",
        action="store_true",
        help="heuristic distance assumptions, not proved",
    )
    args = ap.parse_args()
    all_graphs = words()
    start, scale = initialize()
    coarse = grid(0.08, sharp=args.sharp)
    fine = grid(0.02, 6, sharp=args.sharp)
    validation = grid(0.009, validate=True, sharp=args.sharp)
    indices = (
        [args.index]
        if args.index is not None
        else np.random.default_rng(25)
        .permutation(list(all_graphs))
        .tolist()[args.start :: args.step]
    )
    for index in indices[: args.count]:
        case = Dual(all_graphs[index], scale)
        x = case.fit(start, coarse, [(2e-4, 250), (2e-5, 250)])
        x = case.fit(x, fine, [(4e-5, 130)] * 2 + [(4e-6, 150)] * 3)
        print(
            f"{index},{case.score(x, fine):.8f},{case.score(x, validation):.8f}",
            flush=True,
        )
        if args.export:
            case.export(x, args.export / f"hinge_{index}.json", index)
