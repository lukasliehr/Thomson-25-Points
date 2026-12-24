"""Floating-point model of one shell for the searches in this directory. Nothing here is used in a proof."""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scipy.optimize import minimize

from softplus.proof import U, base, numeric
from softplus.reference import gradient
from wide.chart import WEAK, expansion, lines, separations, shells

N, K = 47, 1128
I, J = np.triu_indices(25, 1)
FORMS = 8


class Model:
    def __init__(self, label, shell):
        self.label, self.shell = label, shell
        self.low, self.high = [float(x.mid()) for x in shells(label)[shell]]
        V, weights, _edges, self.table = base(label)
        self.V = numeric(V)
        self.modes = np.array([float(x.mid()) for x in weights])  # about the Hessian eigenvalues
        energy, _gradient, hessian, rows = expansion(label)
        self.reference = float((energy - U).mid())
        self.H = numeric(hessian)
        # forms Re u_i, Im u_i, Re u_j, Im u_j, Re A, Im A of every pair
        flat = np.array([float(x.mid()) for x in rows]).reshape(300, -1)
        self.forms = flat[:, : FORMS * N].reshape(300, FORMS, N)[:, :6]
        self.chord, self.stretch = np.array([[float(x.mid()) for x in p] for p in separations(label)]).T
        a, n, b = zip(*lines(label))
        mid = lambda rows: np.array([[float(x.mid()) for x in r] for r in rows])
        self.planes = np.hstack([mid(a), mid(n)])
        self.offsets = mid([[x] for x in b])[:, 0]

    def energy(self, z):
        """Energy above the comparison value and its gradient in the chart."""
        _V, Zi, Zj, r, cot = self.table
        q = (self.V @ z).reshape(25, 2)
        d = 1 + (q * q).sum(1)[:, None] / 4
        zi, zj = (Zi @ z)[:, None], (Zj @ z)[:, None]
        D = 1 + cot * (zj - zi) + zi * zj
        value = float((np.sqrt(d[I] * d[J]) / r / abs(D)).sum()) - float(U.mid())
        return value, gradient(self.table, z)[0]

    def penalized(self, z, weight):
        """Energy with penalties for leaving the shell or crossing a line."""
        e, g = self.energy(z)
        r = np.linalg.norm(z)
        out = max(0, r - self.high) - max(0, self.low - r)
        d = np.maximum(0, self.planes @ z - self.offsets)
        return e + weight * (out * out + d @ d), g + 2 * weight * (out * z / max(r, 1e-9) + self.planes.T @ d)

    def lowest(self, w, strong):
        """Low energy over the strong coordinates at given weak ones."""
        for weight in (4.0, 60.0):
            f = lambda x, c=weight: (lambda v: (v[0], v[1][WEAK:]))(self.penalized(np.r_[w, x], c))
            strong = minimize(f, strong, jac=True, method="L-BFGS-B", options={"maxiter": 25}).x
        return np.r_[w, strong]

    def valleys(self, rng, count):
        """Distinct low points of the shell."""
        found = []
        for _ in range(count):
            z = rng.normal(size=N) / np.sqrt(np.maximum(self.modes, 0.3))
            z *= rng.uniform(self.low, self.high) / np.linalg.norm(z)
            for weight in (3.0, 40.0):
                z = minimize(self.penalized, z, args=(weight,), jac=True, method="L-BFGS-B", options={"maxiter": 50}).x
            found.append((self.energy(z)[0], z))
        return [z for _e, z in sorted(found, key=lambda t: t[0])]

    def weak_points(self, rng, count, center=None, size=None):
        """Weak coordinates not excluded by a single line, uniform in a ball."""
        center, size, out = np.zeros(WEAK) if center is None else center, size or self.high, []
        for _ in range(200):
            v = rng.normal(size=(20000, WEAK))
            v *= (size * rng.random(len(v)) ** (1 / WEAK) / np.linalg.norm(v, axis=1))[:, None]
            w = center + v
            w = w[np.linalg.norm(w, axis=1) < self.high]
            room = np.sqrt(self.high**2 - (w * w).sum(1))
            out.append(w[(w @ self.planes[:, :WEAK].T - self.offsets).max(1) <= room])
            if sum(map(len, out)) >= count:
                break
        return np.concatenate(out)[:count]
