"""Optional numerical search for marked-pair rows. The proof uses check.py only."""

import os

for v in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"]:
    os.environ[v] = "1"

import json
from math import comb, sqrt
from pathlib import Path
import numpy as np
from numpy.polynomial import Polynomial as Poly, Legendre
from numpy.polynomial.legendre import legvander
from scipy.special import eval_jacobi, factorial
from scipy.optimize import linprog, minimize
from scipy.ndimage import minimum_filter
import cvxpy as cp

U = 243.812760299
m = 23


def basis(lmax):
    return [(l, k) for l in range(1, lmax + 1) for k in range(0, l + 1, 2)]


def phi(u, v, lmax):
    # real harmonics
    w2 = 1 - u * u - v * v
    mat = []
    for l, k in basis(lmax):
        c = np.sqrt((2 - (k == 0)) * factorial(l - k) / factorial(l + k))
        re = 0
        for j in range(0, k + 1, 2):
            re += comb(k, j) * v ** (k - j) * (-w2) ** (j // 2)
        der = eval_jacobi(l - k, k, k, u) * factorial(l + k) / factorial(l) / 2**k
        mat.append(c * re * der)
    return np.stack(mat, -1)


def initial_grid(lo, hi, n):
    r, s = np.meshgrid(*([np.linspace(lo, hi, n)] * 2))
    return np.stack([r[r >= s], s[r >= s]], axis=1)


def field(d, xy, d0, lmax):
    r, s = xy[:, 0], xy[:, 1]
    t = 1 - d * d / 2
    p = np.sqrt((1 + t) / 2)
    a, b = 1 - r * r / 2, 1 - s * s / 2
    val = phi((a + b) / (2 * p), (a - b) / d, lmax)
    adj = np.array(
        [((1 - d * d / 4) / (1 - d0 * d0 / 4)) ** (l / 2) * (d / d0) ** k for l, k in basis(lmax)]
    )
    return val * adj, 1 / r + 1 / s, (b - t * a) / r**3 + (a - t * b) / s**3, adj


def shifts(q, d, lmax):
    num = []
    for val, (l, k) in zip(q, basis(lmax)):
        norm = sqrt((2 - (k == 0)) * factorial(l - k) / factorial(l + k))
        coef = val * norm / (1 - d * d / 4) ** (l / 2) / (d / 2) ** k
        num.append(round(coef * 2**80))
    return num


def sup(d, xy):
    r, s = xy[:, 0], xy[:, 1]
    D = d**2 - r**2 - s**2
    return (D + 0.1 * (r**2 - s**2) ** 2) / (1 - 1.5 * D)


def near(d, lo, hi, q, c, lmax, d0, mu=None, n=95):
    p = np.sqrt(1 - d * d / 4)
    t = 1 - d * d / 2
    coeff = np.zeros((lmax + 1, lmax + 1))
    # power basis in u,v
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
        if mu is not None:
            D = d * d - r * r - s * s
            V = r * r - s * s
            den = 1 - 1.5 * D
            S = (D + 0.1 * V * V) / den
            y -= mu * S
        if not grad:
            return y
        du = ev(u, v, cu) / (2 * p)
        dv = ev(u, v, cv) / d
        dr = -1 / r**2 + c * (t / r**2 - r / s**3 - 3 * (b - t * a) / r**4) - r * (du + dv)
        ds = -1 / s**2 + c * (t / s**2 - s / r**3 - 3 * (a - t * b) / s**4) - s * (du - dv)
        if mu is not None:
            dr += 2 * r * mu * (1 + 1.5 * S - 0.2 * V) / den
            ds += 2 * s * mu * (1 + 1.5 * S + 0.2 * V) / den
        return y, np.array([dr, ds])

    r, s = np.meshgrid(*([np.linspace(lo, hi, n)] * 2))
    v = f((r, s), False)
    mask = (v <= minimum_filter(v, size=3) + 1e-14) & (r >= s)
    seeds = np.stack([r[mask], s[mask]], 1)
    sol = [
        minimize(f, x, jac=True, bounds=[(lo, hi)] * 2, method="L-BFGS-B", tol=1e-12) for x in seeds
    ]
    return np.stack([v.x for v in sol]), np.array([v.fun for v in sol])


def fitband(lo, hi, lmax=8, hmax=16, its=8, special=True, ends=True, verbose=True):
    rlo = 0.58 if special else lo
    d0 = hi
    h = cp.Variable(hmax + 1)
    c = cp.Variable(nonneg=True)
    bs = basis(lmax)
    q = cp.Variable(len(bs))
    g = np.linspace(0, 2, 1001)
    delv = cp.Variable() if special else 0
    mu = cp.Variable(nonneg=True) if special else 0
    score = cp.Variable()
    bands = [lo, hi] if ends else [hi]
    layers = []
    for d in bands:
        t = 1 - d * d / 2
        w = 1 / d0
        z = cp.Variable()
        _, _, _, adj = field(d, np.array([[1.0, 1.0]]), d0, lmax)
        costs = []
        for l in range(1, lmax + 1):
            ids = [i for i, (l1, k) in enumerate(bs) if l == l1]
            costs.append(cp.quad_over_lin(cp.multiply(q[ids], adj[ids]), h[l]))
        base = (
            m * (m - 1) * h[0] / 2
            - m * cp.sum(h[1:]) / 2
            + (1 + c * (1 + t)) * (1.5 * w - w**3 * (1 - t))
            - sum(costs) / 2
            - U
        )
        layers.append([d, z, base, initial_grid(rlo, 2, 23), initial_grid(rlo, 1.04, 9)])
    dense = np.linspace(0.25, 2, 80001)
    V = legvander(1 - dense * dense / 2, hmax)
    for it in range(its):
        hmin = np.zeros(hmax)
        hmin[:lmax] = 1e-8
        con = [h[1:] >= hmin, cp.multiply(legvander(1 - g * g / 2, hmax) @ h, g) <= 1]
        for d, z, base, points, ss in layers:
            X, F, R, _ = field(d, points, d0, lmax)
            con.append(z <= X @ q + F + c * R)
            if special:
                X, F, R, _ = field(d, ss, d0, lmax)
                con.append(z + delv <= X @ q + F + c * R - mu * sup(d, ss))
            con.append(score <= base + m * z + 2 * delv)
        prob = cp.Problem(cp.Maximize(score), con)
        prob.solve(solver="CLARABEL", tol_gap_rel=1e-9, tol_gap_abs=1e-9, tol_feas=1e-10)
        hv = np.r_[h.value[0], np.maximum(0, h.value[1:])]
        dif = 1 / dense - V @ hv
        hv[0] += dif.min() - 1e-8
        g = np.r_[g, dense[(dif <= minimum_filter(dif, size=3)) & (dif < 1e-6)]]
        estimates = []
        for layer in layers:
            d, z, base, points, ss = layer
            new, v = near(d, rlo, 2, q.value, c.value, lmax, d0)
            layer[3] = np.vstack([points, new])
            delta = 0
            if special:
                delta = delv.value
                extra, vx = near(d, rlo, 1.04, q.value, c.value, lmax, d0, mu.value, n=43)
                layer[4] = np.vstack([ss, extra])
                v = np.r_[v, vx - delta]
            est = base.value + m * v.min() + 2 * delta + (hv[0] - h.value[0]) * m * (m - 1) / 2
            estimates.append(round(float(est), 8))
        if verbose:
            print(it, len(points), score.value, estimates, c.value, flush=True)
    data = {
        "lo": round(lo * 10000),
        "hi": round(hi * 10000),
        "lmax": lmax,
        "h": [round(y * 2**40) for y in hv],
        "c": round(float(c.value) * 2**40),
        "q": shifts(q.value, d0, lmax),
    }
    if special:
        data.update({"mu": round(mu.value * 2**40), "delta": round(float(delv.value) * 2**40)})
    return data


def first(lmax=16):
    g = np.linspace(0.25, 2, 4001)
    res = linprog(
        -np.r_[300, -12.5 * np.ones(lmax)],
        A_ub=legvander(1 - g * g / 2, lmax),
        b_ub=1 / g,
        bounds=[(None, None)] + [(0, None)] * lmax,
    )
    h = res.x
    h[0] -= 1e-6
    g = np.linspace(0.01, 0.46, 10001)
    print(-res.fun, np.min(1 / g - legvander(1 - g * g / 2, lmax) @ h) - U - res.fun)
    return [round(x * 2**40) for x in h]


if __name__ == "__main__":
    data = {"initial": first(), "bands": [], "nonedge": []}
    for lo, hi, L, H, n in [
        (0.46, 0.56, 7, 16, 6),
        (0.56, 0.58, 8, 16, 8),
        (0.58, 0.5838, 13, 22, 13),
    ]:
        data["bands"].append(fitband(lo, hi, L, H, n, special=False))
    for lo, hi, L in [(0.82, 0.88, 6), (0.88, 0.91, 7), (0.91, 0.92, 8), (0.92, 0.925, 13)]:
        data["nonedge"].append(fitband(lo, hi, lmax=L, its=10))
    Path(__file__).with_name("proposed_pair.json").write_text(json.dumps(data, indent=2))
