"""Numerical effect of changing graph-distance and triple constraints. Outside the proof."""

import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "graphs"))
import hinge as h
import numpy as np
from scipy.sparse.csgraph import shortest_path


def reset(g, cut, triangles):
    T, F, base, B, _ = g
    d = np.unique(np.r_[B[:, -2], old, new])
    ff = np.where(d >= cut[:, None], 1 / d, 100000.0)
    if triangles:
        # First Legendre column for each side is P_1/2.
        keep = 6 - 4 * T[:, [0, h.L, 2 * h.L]].sum(axis=1) >= 1.29
        if base is not None:
            base = np.searchsorted(np.flatnonzero(keep), base[keep[base]])
        T, F = T[keep], F[keep]
    return T, F, base, np.c_[h.P(d), d, np.sqrt(4 - d * d)], ff


def solve(i, word):
    case = h.Dual(word, scale)
    G = np.zeros((25, 25))
    G[case.edge] = 1
    G = G + G.T
    dist = shortest_path(G, directed=False)[case.other].astype(int).clip(2, 5)
    case.dist = dist - 1
    case.dist[(dist == 2) & ((G @ G)[case.other] > 1)] = 0
    scores = []
    for coarse, fine, val in banks:
        x = case.fit(start, coarse, [(2e-4, 250), (2e-5, 250)])
        x = case.fit(x, fine, [(4e-5, 130)] * 2 + [(4e-6, 150)] * 3)
        scores.append(case.score(x, val))
        if len(scores) == 1:
            scores.append(case.score(x, banks[1][-1]))
    best = max(scores[1:])
    print(
        f"{i},{sum(case.dist == 1)},{sum(dist == 4)},{sum(dist == 5)},{scores[0]:.7f},{scores[1]:.7f},{scores[2]:.7f},{best - scores[0]:.7f}",
        flush=True,
    )


if __name__ == "__main__":
    start, scale = h.initialize()
    old = np.sqrt(0.925**2 + np.array([0, 0, 1, 2, 2]) * 0.5838**2)
    new = np.array([0.925, np.sqrt(0.88), 1.2, 1.5, 1.75])
    base = [h.grid(0.08), h.grid(0.02, 6), h.grid(0.009, validate=True)]
    banks = [[reset(g, c, j) for g in base] for j, c in enumerate((old, new))]
    words = h.words()
    print("index,one_common,pairs4,pairs5,old,restricted,refit,best_improvement", flush=True)
    for i in [430, 8400, 429, 6066, 427]:
        solve(i, words[i])
