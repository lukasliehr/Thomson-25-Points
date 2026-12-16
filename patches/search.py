"""Sampled search for closed-star certificates. Does not verify inequalities."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "graphs"))
from importlib import import_module as _import

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
G = _import("graphs.search")
from structure import boundary, motif
from graphs.search import (
    N,
    L,
    R,
    RANK,
    NON,
    LO,
    U,
    initialize,
    softmax,
    np,
    minimize,
    json,
)


def grid(*args, **kwargs):
    T, F, base, B, _ = G.grid(*args, **kwargs)
    # Recover the sampled edge lengths from the degree-one columns.
    abc = np.sqrt(2 - 4 * T[:, [0, L, 2 * L]])
    lo = np.r_[LO, np.sqrt(NON**2 + np.arange(3) * LO**2)]
    d = np.unique(
        np.r_[np.linspace(LO, 2, 1280 if kwargs.get("validate") else 142), lo]
    )
    ff = np.where(d >= lo[:, None], 1 / d, 100000.0)
    return np.c_[T, -0.5 / abc], F, base, G.P(d), ff


class Patch:
    def __init__(self, stars, scale):
        F, edges, mult, dist = boundary(stars)
        self.stars = stars
        self.scale = scale
        self.F = np.array(F)
        self.ne = len(edges)
        self.closed = np.array([i in stars for i in range(N)])
        self.edge = tuple(np.array(edges).T)
        M = np.full((N, N), -1)
        M[self.edge] = np.arange(self.ne)
        M[(self.edge[1], self.edge[0])] = np.arange(self.ne)
        self.other = np.where(np.triu(M == -1, 1))
        self.dist = np.array(dist)[self.other] - 1
        a, b = self.F[:, [1, 2, 0]], self.F[:, [2, 0, 1]]
        self.id = M[a, b]
        self.sign = np.sign(a - b)
        self.full = np.array(mult) == 2
        self.share = 2.0 / np.array(mult)[self.id]
        self.bounds = (
            [(None, None)] * (R + 1 + N)
            + [(0, None)] * (3 * self.ne)
            + [(None, None)] * (2 * self.ne)
        )

    def decode(self, x):
        return (
            x[:R].reshape(L, N, RANK) * self.scale,
            (0.04 * x[R + 1 : R + N + 1] + 0.06 * x[R]) * self.closed,
            0.08 * x[R + N + 1 :].reshape(5, self.ne) * self.full,
        )

    def score(self, x, grid, sigma=0, active=None, select=0):
        Y, lam, m = self.decode(x)
        A = Y @ Y.transpose(0, 2, 1)
        i, j = self.edge
        h, k = self.other
        Q = m[:, self.id]
        Q[3:] *= self.sign[None]
        rows = np.c_[
            (A[:, i, j].T[self.id] * self.share[..., None]).reshape(len(self.F), 3 * L),
            lam[self.F],
            Q.transpose(1, 0, 2).reshape(len(self.F), -1),
            self.share - 1,
        ]
        T, F, _, B, ff = grid
        if active is not None:
            T, F = active
            w = (T @ rows[:, :, None])[:, :, 0] - F
        else:
            w = rows @ T.T - F
        if select:
            return np.argpartition(w, -select, axis=1)[:, -select:]
        v = A[:, h, k].T @ B.T - ff[self.dist]
        loss = 0.5 * np.trace(A, axis1=1, axis2=2).sum() - 2 * np.pi * lam.sum()
        if not sigma:
            return -(loss + w.max(axis=1).sum() + v.max(axis=1).sum()) - U
        obs, sw = softmax(w, sigma)
        others, sv = softmax(v, sigma)
        D = sw @ T if active is None else (sw[:, None, :] @ T)[:, 0, :]
        Gd = np.zeros((self.ne, L))
        np.add.at(
            Gd,
            self.id,
            D[:, : 3 * L].reshape(len(self.F), 3, L) * self.share[..., None],
        )
        grad = np.zeros_like(A)
        grad[:, np.arange(N), np.arange(N)] = 1
        grad[:, i, j] = grad[:, j, i] = Gd.T
        grad[:, h, k] = grad[:, k, h] = (sv @ B).T
        dl = (
            np.bincount(
                self.F.ravel(), weights=D[:, 3 * L : 3 * L + 3].ravel(), minlength=N
            )
            - 2 * np.pi
        ) * self.closed
        z = D[:, 3 * L + 3 : -3].reshape(len(self.F), 5, 3).transpose(1, 0, 2)
        z[3:] *= self.sign[None]
        dm = (
            np.array([np.bincount(self.id.ravel(), weights=w.ravel()) for w in z])
            * self.full
        )
        return loss + obs + others, np.r_[
            ((grad @ Y) * self.scale).ravel(),
            0.06 * dl.sum(),
            0.04 * dl,
            0.08 * dm.ravel(),
        ]

    def fit(self, x, grid, steps):
        T, F, base, _, _ = grid
        active = None
        if base is not None:
            chosen = np.broadcast_to(base, (len(self.F), len(base)))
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
                options=dict(maxiter=n, maxcor=14, ftol=1e-12),
            )
            x = res.x
        return x

    def export(self, x, path):
        Y, lam, m = self.decode(x)
        scale = 2**24
        z, l, p = [np.rint(a * scale).astype(int).tolist() for a in (Y, lam, m)]
        data = dict(stars=self.stars, scale=scale, Z=z, lam=l, params=p)
        path.write_text(json.dumps(data, separators=(",", ":")))


def run(work, save=None, long=False):
    if save:
        Path(save).mkdir(exist_ok=True, parents=True)
    start, scale = initialize()
    coarse = grid(0.08)
    fine = grid(0.02, 5)
    validation = grid(0.009, validate=True)
    for name, stars in work:
        o = Patch(stars, scale)
        x = o.fit(start[: len(o.bounds)], coarse, [(2e-4, 250), (2e-5, 250)])
        x = o.fit(x, fine, [(4e-5, 140)] * 2 + [(4e-6, 165)] * 3)
        if long:
            x = o.fit(x, fine, [(2e-6, 320)] * 4)
        print(
            name,
            len(stars),
            len(set(i for t in stars.values() for i in t) | set(stars)),
            len(o.F),
            round(o.score(x, fine), 6),
            round(o.score(x, validation), 6),
            flush=True,
        )
        if save:
            o.export(x, Path(save) / (name + ".json"))


if __name__ == "__main__":
    run([(s, motif(s)) for s in sys.argv[1:]], "proposals")
