"""Optional linear programs for lower bounds on the number of short edges."""

import json
from pathlib import Path
import os

for v in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"]:
    os.environ[v] = "1"
import numpy as np
from scipy.optimize import linprog
from numpy.polynomial.legendre import legvander
from itertools import combinations_with_replacement as cwr

U = 243.812760299


def mesh(step=0.015, D=0.925, cap=0.607, lo=0.5838, knots=[]):
    g = np.unique(np.r_[np.arange(lo, cap * 2, step), cap * 2, D, D - 0.000001, knots])
    a = np.array(list(cwr(g, 3)))
    A = a * a
    B = np.roll(A, 1, 1)
    C = np.roll(A, 2, 1)
    Z = B + C - A
    mask = Z[:, 0] ** 2 < (4 - A[:, 0] / cap**2) * B[:, 0] * C[:, 0]
    bb = np.arcsin(Z[mask] / np.sqrt(((4 - A) * B * C)[mask]))
    return a[mask], bb


def opt(
    D=0.925, H=13, cap=0.607, step=0.015, knots=(0.925, 1, 1.05, 1.214), angle=True, verbose=False
):
    p = len(knots)
    a, b = mesh(step, D, cap, knots=knots)
    r = np.linspace(0.925, 2, 2001)
    nz = int(angle)
    bb = np.roll(a, 1, 1)
    cc = np.roll(a, 2, 1)
    cos = (bb * bb + cc * cc - a * a) / (2 * bb * cc)
    P = np.zeros((len(a), p))
    for i in range(p):
        P[:, i] = np.sum(cos * np.interp(a, knots, np.eye(p)[i], left=0), 1)
    fa = np.column_stack(
        [
            np.ones(len(a)),
            np.zeros(len(a)),
            np.sum(legvander(1 - a * a / 2, H)[:, :, 1:], 1) / 2,
            (b.sum(1) - 25 * np.pi / 46)[:, None][:, :nz],
            P,
            -np.sum(1 / a, 1) / 2,
        ]
    )
    fb = np.sum(a < D, 1) / 2
    na = np.c_[
        np.zeros(len(r)),
        np.ones(len(r)),
        legvander(1 - r * r / 2, H)[:, 1:],
        np.zeros((len(r), nz + p)),
        -1 / r,
    ]
    c = np.r_[46, 231, -12.5 * np.ones(H), np.zeros(nz + p), -U]
    bounds = [(-2000, 2000)] * 2 + [(0, 1000)] * H + [(-1000, 1000)] * nz + [(0, 1000)] * (p + 1)
    sel = np.arange(0, len(a), max(1, len(a) // 120))
    for it in range(120):
        res = linprog(
            -c,
            A_ub=np.vstack((na, fa[sel])),
            b_ub=np.r_[np.zeros(len(r)), fb[sel]],
            bounds=bounds,
            options={"primal_feasibility_tolerance": 1e-8, "dual_feasibility_tolerance": 1e-8},
        )
        if not res.success:
            print("error", res.message)
            return
        excess = fa @ res.x - fb
        if excess.max() < 2e-8:
            break
        new = np.flatnonzero(excess > 1e-8)
        if len(new) > 40:
            new = new[np.argsort(-excess[new])[:40]]
        sel = np.unique(np.r_[sel, new])
    if verbose:
        wt = -res.ineqlin.marginals[len(r) :]
        act = wt > 1e-6
        print(np.c_[wt[act], a[sel[act]], np.rad2deg(b[sel[act]])].round(5))
        print(res.x.round(5))
    print(
        "D,H,cap,p,angle,step",
        D,
        H,
        cap,
        p,
        angle,
        step,
        -res.fun,
        res.x[2 + H : -1].round(5),
        flush=True,
    )
    return res.x


if __name__ == "__main__":
    rows = []
    for D, n in [(0.925, 56), (1, 59), (1.05, 63), (1.1, 65), (1.15, 67), (1.2, 68)]:
        knots = (0.935, D, 1.214) if D >= 1 else (0.925, 1.214)
        z = opt(D, H=13, cap=0.61, step=0.009, knots=knots)
        rows.append(
            dict(
                D=round(10000 * D),
                count=n,
                knots=[round(10000 * x) for x in knots],
                v=[round(2**36 * x) for x in z[1:]],
            )
        )
    Path(__file__).with_name("proposed_density.json").write_text(json.dumps(rows, indent=2))
