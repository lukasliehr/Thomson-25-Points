"""Optional search for the cap-axis shift on a cofacial pair."""

import json
from pathlib import Path
from pair import (
    cp,
    np,
    legvander,
    m,
    U,
    minimum_filter,
    basis,
    field,
    initial_grid,
    shifts,
    near,
    phi,
)
from numpy.polynomial.legendre import legmulx


def eweights(H, h):
    M = np.zeros((H + 1, H))
    for i in range(H):
        v = np.eye(H)[i]
        M[i, i] = h
        M[: i + 2, i] -= legmulx(v)
    return M


def edgefit(lo, hi, hlo=0.795, hhi=None, lmax=8, hmax=13, its=9, verbose=True):
    rlo = 0.5838
    if hhi is None:
        hhi = np.sqrt(1 - lo * lo / 4)
    d0 = lo
    h = cp.Variable(hmax + 1)
    c = cp.Variable()
    bs = basis(lmax)
    q = cp.Variable(len(bs))
    z = cp.Variable()
    g = cp.Variable(hmax)
    grid = np.linspace(0, 2, 1001)
    disk = np.linspace(-1, hhi, 1001)
    objective = cp.Variable()
    layers = []
    for d in [lo, hi]:
        t = 1 - d * d / 2
        p = np.sqrt(1 - d * d / 4)
        w = 1 / d0
        z = cp.Variable()
        _, _, _, adj = field(d, np.array([[1.0, 1.0]]), d0, lmax)
        bounds = []
        for hc in [hlo, min(p, hhi)]:
            e = eweights(hmax, hc) @ g
            Y = phi(hc / p, 0, lmax)
            cost = 0
            for j in range(1, hmax + 1):
                ids = np.array([i for i, (l, k) in enumerate(bs) if l == j])
                if len(ids):
                    rest = np.sqrt(max(0, 1 - sum(Y[ids] ** 2)))
                    v = cp.hstack([cp.multiply(q[ids], adj[ids]) + e[j] * Y[ids], rest * e[j]])
                else:
                    v = e[j]
                cost += cp.quad_over_lin(v, h[j])
            base = (
                m * (m - 1) * h[0] / 2
                - m * cp.sum(h[1:]) / 2
                + (1 + c * (1 + t)) * (1.5 * w - w**3 * (1 - t))
                - cost / 2
                - U
                - m * e[0]
            )
            bounds.append(base)
        layers.append([d, z, bounds, initial_grid(rlo, 2, 25)])
    dense = np.linspace(0.25, 2, 50001)
    V = legvander(1 - dense * dense / 2, hmax)
    fine = np.linspace(-1, hhi, 50001)
    W = legvander(fine, hmax - 1)
    for it in range(its):
        con = [
            h[1:] >= 1e-8,
            cp.multiply(legvander(1 - grid * grid / 2, hmax) @ h, grid) <= 1,
            legvander(disk, hmax - 1) @ g >= 0,
            c >= -0.4,
        ]
        for d, z, bounds, points in layers:
            X, F, R, _ = field(d, points, d0, lmax)
            con.append(z <= X @ q + F + c * R)
            con.extend([objective <= base + m * z for base in bounds])
        prob = cp.Problem(cp.Maximize(objective), con)
        prob.solve(solver="CLARABEL", tol_gap_rel=1e-9, tol_gap_abs=1e-9, tol_feas=1e-10)
        hv = np.r_[h.value[0], np.maximum(0, h.value[1:])]
        dif = 1 / dense - V @ hv
        hv[0] += dif.min() - 1e-8
        grid = np.r_[grid, dense[(dif <= minimum_filter(dif, size=3)) & (dif < 1e-6)]]
        gv = g.value.copy()
        gd = W @ gv
        gv[0] -= gd.min() - 1e-9
        disk = np.r_[disk, fine[(gd <= minimum_filter(gd, size=3)) & (gd < 1e-6)]]
        estimates = []
        for layer in layers:
            d, z, bounds, points = layer
            new, v = near(d, rlo, 2, q.value, c.value, lmax, d0)
            layer[3] = np.vstack([points, new])
            est = (
                min(base.value for base in bounds)
                + m * v.min()
                + (hv[0] - h.value[0]) * m * (m - 1) / 2
            )
            estimates.append(round(float(est), 8))
        if verbose:
            print(it, len(points), objective.value, estimates, c.value, flush=True)
    return {
        "lo": round(lo * 10000),
        "hi": round(hi * 10000),
        "lmax": lmax,
        "h": [round(y * 2**40) for y in hv],
        "c": round(float(c.value) * 2**40),
        "q": shifts(q.value, d0, lmax),
        "g": [round(y * 2**40) for y in gv],
    }


if __name__ == "__main__":
    data = []
    for lo, hi, L in [(1.2, 1.214, 8), (1.19, 1.2, 8), (1.185, 1.19, 8), (1.18, 1.185, 11)]:
        data.append(edgefit(lo, hi, lmax=L, its=10))
    data.append(edgefit(1.1775, 1.18, lmax=13, hmax=13, its=10))
    data.append(edgefit(1.175, 1.1775, lmax=13, hmax=16, its=12))
    Path(__file__).with_name("proposed_edge_bound.json").write_text(json.dumps(data, indent=2))
