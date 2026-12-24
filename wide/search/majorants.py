"""Fit the quartic remainder majorants of a shell by linear programming.

python -B wide/search/majorants.py LABEL SHELL OUTPUT.npy --jobs N

Each pair function has four real variables. The twelve coefficients minimize the mean of the form over typical displacements, the
lowest-energy points of the shell above random weak coordinates, plus a small multiple of its mean over all directions. Without the
second term rare directions get large coefficients and the matrix problems become ill-conditioned. The inequality is imposed on
samples of the interior, of both parts of the boundary and of their intersection, and on local minima found from the worst samples.
"""

import argparse
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from wide.search.model import N, WEAK, Model

MARGIN, SPREAD, BOUND = 0.1, 0.15, 12.0  # in units of |u|^4, weight of the uniform mean, bound for the coefficients


def parts(b, u):
    ui, uj = u[:, 0] + 1j * u[:, 1], u[:, 2] + 1j * u[:, 3]
    A, B = b * (uj - ui), ui * uj
    p, q = abs(ui) ** 2, abs(uj) ** 2
    return A.real, A.imag, B.real, B.imag, (p + q) / 2, (p - q) / 2


def remainder(b, u):
    """Fourth-order polynomial minus the exact pair function, and the squared ratio of the chord to the reference chord."""
    x, z, C, D, y, t = parts(b, u)
    re, im = 1 + x + C, z + D
    r2, G2 = re * re + im * im, (1 + y) ** 2 - t * t
    r, G = np.sqrt(r2), np.sqrt(G2)
    euler = (2 * (1 + y) * y - 2 * t * t) / (G * r) - G * (re * (x + 2 * C) + im * (z + 2 * D)) / r**3
    H = x * x + z * z + 2 * C
    p2 = (3 * x * x - H) / 2
    p3 = -x * C - z * D + 1.5 * x * H - 2.5 * x**3
    p4 = -(C * C + D * D) / 2 + 3 * x * (x * C + z * D) + 3 * H * H / 8 - 15 * x * x * H / 4 + 35 * x**4 / 8
    taylor = 1 - 0.8 * x + 0.6 * (y + p2) + 0.4 * (p3 - x * y) + 0.2 * (p4 + y * p2 - t * t / 2)
    return taylor - (G / r - euler / 5), r2 / G2


def monomials(b, u):
    x, z, C, D, y, _t = parts(b, u)
    return np.stack([x**4, x * x * z * z, z**4, x * x * C, z * z * C, x * z * D, x * x * y, z * z * y, C * C, D * D, y * y, C * y], -1)


def directions(rng, count):
    """Half of them with a dominating relative motion."""
    v = rng.normal(size=(count, 4))
    h = count // 2
    d, e = v[:h, :2].copy(), rng.choice([0.05, 0.15, 0.4, 0.7], h)[:, None] * v[:h, 2:]
    v[:h] = np.hstack([e - d, e + d])
    return v / np.linalg.norm(v, axis=1)[:, None]


def boundary(rng, b, least, size, count):
    s = directions(rng, count) * size
    inside = remainder(b, s)[1] >= least
    good, bad = s[inside], s[~inside]
    out = [good]
    if len(bad):
        steps = np.linspace(0, 1, 33)[1:]
        first = np.argmax([remainder(b, bad * t)[1] < least for t in steps], axis=0)
        hi, lo = steps[first], steps[first] - 1 / 32
        for _ in range(40):
            m = (lo + hi) / 2
            ok = remainder(b, bad * m[:, None])[1] >= least
            lo, hi = np.where(ok, m, lo), np.where(ok, hi, m)
        out.append(bad * lo[:, None])
        if len(good):
            start, lo, hi = good[rng.integers(0, len(good), len(bad))], np.zeros(len(bad)), np.ones(len(bad))

            def arc(t):
                q = start * (1 - t)[:, None] + bad * t[:, None]
                return q / np.linalg.norm(q, axis=1)[:, None] * size

            for _ in range(40):
                m = (lo + hi) / 2
                ok = remainder(b, arc(m))[1] >= least
                lo, hi = np.where(ok, m, lo), np.where(ok, hi, m)
            out.append(arc(lo))
    return np.concatenate(out)


def fit(job):
    chord, b, high, typical, seed = job
    rng, size, least = np.random.default_rng(seed), high / 2 * 1.00002, (0.5838 / chord * 0.99999) ** 2

    def rows(u):
        value, ratio = remainder(b, u)
        n4 = (u * u).sum(1) ** 2
        ok = (ratio >= least * (1 - 2e-9)) & (n4 > 1e-9)
        return monomials(b, u)[ok] / n4[ok][:, None], value[ok] / n4[ok], u[ok]

    def descend(x, u):
        def slack(u):
            value, ratio = remainder(b, u)
            return np.where(ratio >= least * (1 - 2e-9), (monomials(b, u) @ x - value) / (u * u).sum(1) ** 2, 9e9)

        best, step = slack(u), 0.05 * size
        for _ in range(26):
            for _ in range(3):
                t = u + step * rng.normal(size=u.shape)
                t *= np.minimum(1, size / np.linalg.norm(t, axis=1))[:, None]
                s = slack(t)
                u, best = np.where((s < best)[:, None], t, u), np.minimum(best, s)
            step *= 0.8
        return u, best

    def interior(count):
        return directions(rng, count) * (size * rng.random(count) ** 0.4)[:, None]

    mean = lambda u: monomials(b, u).mean(0) / ((u * u).sum(1) ** 2).mean()
    objective = mean(typical) + SPREAD * mean(directions(rng, 20000) * size)
    objective /= abs(objective).max()
    M, c, _ = rows(np.concatenate([interior(5000), boundary(rng, b, least, size, 3000)]))
    lhs, rhs, calm = [M], [c], 0
    for _ in range(60):
        lp = linprog(objective, A_ub=-np.concatenate(lhs), b_ub=-(np.concatenate(rhs) + MARGIN), bounds=[(-BOUND, BOUND)] * 12, method="highs")
        if lp.status:
            raise ArithmeticError("no majorant")
        x = lp.x
        M, c, u = rows(np.concatenate([interior(20000), boundary(rng, b, least, size, 20000)]))
        worst = np.argsort(M @ x - c)
        u, slack = descend(x, u[np.r_[worst[:240], rng.integers(0, len(c), 160)]])
        calm = calm + 1 if slack.min() > 0.6 * MARGIN else 0
        if calm == 3:
            break
        M2, c2, _ = rows(u)
        keep = M2 @ x - c2 < 1.0005 * MARGIN
        lhs += [M[worst[:60]], M2[keep]]
        rhs += [c[worst[:60]], c2[keep]]
    return x, slack.min()


def typical_point(job):
    label, shell, w, seed = job
    model, rng = Model(label, shell), np.random.default_rng(seed)
    s = rng.normal(size=N - WEAK) / np.sqrt(model.modes[WEAK:])
    s *= max(np.sqrt(max(0, model.low**2 - w @ w)), 0.05) / np.linalg.norm(s)
    return model.lowest(w, s)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("label", type=int)
    parser.add_argument("shell", type=int)
    parser.add_argument("output")
    parser.add_argument("--jobs", type=int, default=1)
    a = parser.parse_args()
    start, model, rng = time.time(), Model(a.label, a.shell), np.random.default_rng(1)
    points = model.weak_points(rng, 90)
    with ProcessPoolExecutor(a.jobs) as pool:
        z = list(pool.map(typical_point, [(a.label, a.shell, w, i) for i, w in enumerate(points)], chunksize=5))
        z = [x for x in z if 0.97 * model.low < np.linalg.norm(x) < 1.01 * model.high] + model.valleys(rng, 8)[:4] * 6
        u = np.einsum("pai,ni->pna", model.forms[:, :4], np.array(z))
        jobs = [(model.chord[p], model.stretch[p], model.high, u[p], p) for p in range(300)]
        result = list(pool.map(fit, jobs, chunksize=2))
    alpha = np.array([x for x, _s in result])
    np.save(a.output, alpha)
    loss = sum(monomials(model.stretch[p], u[p]) @ alpha[p] / model.chord[p] for p in range(300))
    print(f"mean loss {loss.mean():.4f}, largest {loss.max():.4f}, least margin {min(s for _x, s in result):.3f}, {time.time() - start:.0f}s")


if __name__ == "__main__":
    main()
