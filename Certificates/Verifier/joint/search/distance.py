"""Optional numerical search for the two higher graph distances."""

import os

for v in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"]:
    os.environ[v] = "1"
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "marked" / "search"))
from pair import (
    cp,
    np,
    legvander,
    m,
    U,
    minimum_filter,
    basis,
    field,
    shifts,
    factorial,
    sqrt,
    comb,
    Legendre,
    Poly,
    minimize,
)


def rects(d4=None):
    return [(0.5838, 1.2), (0.925, 0.925)] if d4 is None else [(0.5838, d4), (0.925, 1.2)]


def grid(d4, n):
    out = []
    for a, b in rects(d4):
        x, y = np.meshgrid(np.linspace(a, 2, n), np.linspace(b, 2, n))
        out.append(np.stack((x[x <= y], y[x <= y]), axis=1))
    return np.vstack(out)


def refine(d, d0, lmax, d4, c, q, n=91):
    p = np.sqrt(1 - d * d / 4)
    t = 1 - d * d / 2
    coeff = np.zeros((lmax + 1, lmax + 1))
    from numpy.polynomial.polynomial import polyval2d as ev, polyder

    for (l, k), coef in zip(basis(lmax), q):
        norm = sqrt((2 - (k == 0)) * factorial(l - k) / factorial(l + k))
        fac = (p / np.sqrt(1 - d0 * d0 / 4)) ** l * (d / d0) ** k
        pc = Legendre.basis(l).deriv(k).convert(kind=Poly).coef * coef * norm * fac
        for j in range(0, k + 1, 2):
            for i in range(j // 2 + 1):
                for h in range(j // 2 - i + 1):
                    cj = (
                        comb(k, j)
                        * comb(j // 2, i)
                        * comb(j // 2 - i, h)
                        * (-1) ** (j // 2 - i - h)
                    )
                    coeff[2 * i : 2 * i + len(pc), k - j + 2 * h] += pc * cj
    cu = polyder(coeff, axis=0)
    cv = polyder(coeff, axis=1)

    def f(x, grad=True):
        r, s = x
        a, b = 1 - r * r / 2, 1 - s * s / 2
        u, v = (a + b) / (2 * p), (a - b) / d
        y = 1 / r + 1 / s + c * ((b - t * a) / r**3 + (a - t * b) / s**3) + ev(u, v, coeff)
        if not grad:
            return y
        du = ev(u, v, cu) / (2 * p)
        dv = ev(u, v, cv) / d
        dr = -1 / r**2 + c * (t / r**2 - r / s**3 - 3 * (b - t * a) / r**4) - r * (du + dv)
        ds = -1 / s**2 + c * (t / s**2 - s / r**3 - 3 * (a - t * b) / s**4) - s * (du - dv)
        return y, np.array([dr, ds])

    sol = []
    for xlo, ylo in rects(d4):
        r, s = np.meshgrid(np.linspace(xlo, 2, n), np.linspace(ylo, 2, n))
        v = f((r, s), False)
        mask = v <= minimum_filter(v, size=3) + 1e-14
        seeds = np.stack([r[mask], s[mask]], 1)
        sol.extend(
            [
                minimize(f, x, jac=True, bounds=[(xlo, 2), (ylo, 2)], method="L-BFGS-B", tol=1e-12)
                for x in seeds
            ]
        )
    return np.stack([v.x for v in sol]), np.array([v.fun for v in sol])


def affine(lo, hi, L=7, H=13, d4=None, its=8, verbose=False):
    h = cp.Variable(H + 1)
    bs = basis(L)
    q = cp.Variable((2, len(bs)))
    c = cp.Variable(2)
    obj = cp.Variable()
    g = np.linspace(0, 2, 1001)
    d0 = (lo + hi) / 2
    layers = []
    for d in [lo, d0, hi]:
        t = 1 - d * d / 2
        w = 1 / hi
        z = cp.Variable()
        c0 = (hi * hi - d * d) / (hi * hi - lo * lo)
        _, _, _, adj0 = field(d0, np.array([[1.0, 1.0]]), lo, L)
        _, _, _, adj1 = field(d0, np.array([[1.0, 1.0]]), hi, L)
        _, _, _, adj = field(d, np.array([[1.0, 1.0]]), d0, L)
        qd = cp.multiply(q[0], adj0 * c0) + cp.multiply(q[1], adj1 * (1 - c0))
        cd = c[0] * c0 + c[1] * (1 - c0)
        costs = []
        for l in range(1, L + 1):
            ids = [i for i, (l1, k) in enumerate(bs) if l == l1]
            costs.append(cp.quad_over_lin(cp.multiply(qd[ids], adj[ids]), h[l]))
        base = (
            m * (m - 1) * h[0] / 2
            - m * cp.sum(h[1:]) / 2
            + (1 + cd * (1 + t)) * (1.5 * w - w**3 * (1 - t))
            - sum(costs) / 2
            - U
        )
        layers.append([d, z, base, grid(d4, 13), qd, cd])
    dense = np.linspace(0.25, 2, 40001)
    V = legvander(1 - dense * dense / 2, H)
    for it in range(its):
        hmin = np.zeros(H)
        hmin[:L] = 1e-8
        con = [c >= -0.499, h[1:] >= hmin, cp.multiply(legvander(1 - g * g / 2, H) @ h, g) <= 1]
        for d, z, base, points, qd, cd in layers:
            X, F, R, _ = field(d, points, d0, L)
            con.extend([z <= X @ qd + F + cd * R, obj <= base + m * z])
        prob = cp.Problem(cp.Maximize(obj), con)
        prob.solve(solver="CLARABEL", tol_gap_rel=1e-8, tol_gap_abs=1e-9, tol_feas=1e-9)
        hv = np.r_[h.value[0], np.maximum(0, h.value[1:])]
        dif = 1 / dense - V @ hv
        hv[0] += dif.min() - 1e-8
        g = np.r_[g, dense[(dif <= minimum_filter(dif, size=3)) & (dif < 1e-6)]]
        estimates = []
        for layer in layers:
            d, z, base, points, qd, cd = layer
            new, v = refine(d, d0, L, d4, cd.value, qd.value)
            layer[3] = np.vstack([points, new])
            est = base.value + m * v.min() + (hv[0] - h.value[0]) * m * (m - 1) / 2
            estimates.append(round(float(est), 8))
        if verbose:
            print(it, len(points), obj.value, estimates, c.value, flush=True)
    data = {
        "lo": round(lo * 10000),
        "hi": round(hi * 10000),
        "lmax": L,
        "h": [round(y * 2**40) for y in hv],
        "c": [round(float(x) * 2**40) for x in c.value],
        "q": [shifts(q.value[0], lo, L), shifts(q.value[1], hi, L)],
    }

    return data


if __name__ == "__main__":
    rows = {"four": [], "five": []}
    for lo, hi, L in [(1.33, 1.43, 7), (1.43, 1.48, 7), (1.48, 1.495, 8), (1.495, 1.5, 9)]:
        rows["four"].append(affine(lo, hi, L, its=7 if lo == 1.33 else 8))
    for lo, hi, L in [(1.60, 1.70, 6), (1.70, 1.74, 7), (1.74, 1.75, 8)]:
        rows["five"].append(affine(lo, hi, L, d4=1.49))
    Path(__file__).with_name("proposed_hops.json").write_text(json.dumps(rows, indent=2))
