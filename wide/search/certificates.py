"""Search for the matrix certificates of one shell until check.py accepts the cover.

python -B wide/search/certificates.py LABEL SHELL WORKDIR --jobs N --hours H [--majorants FILE.npy] [--start FILE.xz]

The majorants are those of wide/majorants.xz unless a file from majorants.py is given. With --start the search begins with the
certificates of a stored file, for example wide/certificates/0_1.xz.

Certificates maximize the mean of their polynomial over sample points: first over the whole shell, then over the points inside its
inner radius if necessary, and then over clusters of points that no certificate excludes yet. Boxes left open by a quick cover are
added to the sample. WORKDIR keeps everything found, and a new start continues from there. The result is WORKDIR/certificates.xz.
"""

import argparse
import ctypes
import lzma
import os
import pickle
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from wide import check
from wide.chart import WEAK, lines, shells
from wide.search.model import Model

N, K, T, UNIT = check.N, check.K, check.T, check.UNIT
H0, H1 = check.HEAD, 0.7071
STEP, FINE = 2.0**-17, 2.0**-26  # rounding of the stored matrices
IU, JU = np.triu_indices(N)
EXPLICIT = np.r_[0, 1 + np.arange(WEAK), 1 + N + np.nonzero(JU < WEAK)[0]]


def pointer(a):
    return a.ctypes.data_as(ctypes.c_void_p)


def library(work):
    """project.cpp with the LAPACK of an installed OpenBLAS or MKL. LAPACK_FLAGS may name another one."""
    out = Path(work) / "project.so"
    if not out.exists():
        flags = os.environ.get("LAPACK_FLAGS", "-llapack -lblas")
        source = Path(__file__).with_name("project.cpp")
        code = os.system(f"g++ -std=c++20 -O3 -march=native -ffast-math -shared -fPIC -o {out}.tmp {source} {flags} && mv {out}.tmp {out}")
        check.require(code == 0, "compilation")
    lib = ctypes.CDLL(str(out))
    lib.create.restype = ctypes.c_void_p
    return lib


class Problem:
    """Arrays of the comparison polynomial in the coordinates y=z/sigma, divided by UNIT^2."""

    def __init__(self, label, shell, alpha, work):
        with TemporaryDirectory() as root:
            exact = check.Shell(label, shell, check.build(root), alpha)
        self.model, self.sigma = Model(label, shell), exact.sigma
        s, dm = self.sigma, check.DM
        v = s[IU] * s[JU] * dm
        self.con = self.model.reference / UNIT**2
        self.B = 0.3 * self.model.H * np.outer(s, s) / UNIT**2
        self.C = exact.C * s[:, None] * v[None, :] / UNIT**2
        self.Q = exact.Q * np.outer(v, v) / UNIT**2
        self.d, self.c, self.low = s**2 / self.model.high**2, s**2 / UNIT**2, self.model.low
        planes = self.model.planes
        self.weak_lines, self.normal = planes[:, :WEAK], np.ascontiguousarray(planes[:, WEAK:] * s[WEAK:]).T / UNIT**2
        self.offsets, J = self.model.offsets, len(planes)
        quad, d, late = H1**4 + 2 * H0**2, self.d, np.arange(N) >= WEAK
        near = np.outer(~late, ~late)
        full = (d @ d + 2 * d[:, None] ** 2 + 2 * d[None, :] ** 2) / 6
        weights = 1 + np.where(near, (d[WEAK:] @ d[WEAK:]) / 6, full + 1 / quad)
        D = np.diag(np.diag(weights)) + np.outer(d, d) / 6
        D[:WEAK, :WEAK] -= np.outer(d[:WEAK], d[:WEAK]) / 6
        c = np.where(late, self.c, 0)
        E = np.block([[D, c[:, None] / quad], [c[None, :] / quad, np.array([[1 + c @ c / quad]])]])
        line = np.linalg.inv(0.5 * self.normal.T @ self.normal / (H0 * H1) ** 2 + np.eye(J))
        arrays = [self.B, self.C, self.Q, np.zeros(N), self.normal, d, self.c, np.linalg.inv(E), np.linalg.inv(D), line, 1 / weights]
        self.kept, self.lib = [np.ascontiguousarray(a, float) for a in arrays], library(work)
        self.handle = ctypes.c_void_p(self.lib.create(*map(pointer, self.kept), J, WEAK, ctypes.c_double(H0), ctypes.c_double(H1)))
        self.weak = EXPLICIT.astype(np.int32)

    def monomials(self, w):
        y = w / self.sigma[:WEAK]
        p = np.nonzero(JU < WEAK)[0]
        e = y[:, IU[p]] * y[:, JU[p]] * check.DM[p]
        return y, e, np.hstack([np.full((len(w), 1), H0), H1 * y, e])

    def values(self, state, w):
        """The free polynomial at weak points."""
        M, G, m = state[:3]
        m, (y, e, all_) = np.maximum(m, 0), self.monomials(w)
        p = np.nonzero(JU < WEAK)[0]
        form = lambda a, A, b: np.einsum("ni,ij,nj->n", a, A, b)
        v = self.con + form(y, self.B[:WEAK, :WEAK], y) + form(y, self.C[:WEAK][:, p], e) + form(e, self.Q[np.ix_(p, p)], e)
        v -= form(all_, M[np.ix_(EXPLICIT, EXPLICIT)], all_) + (1 - (y * y) @ self.d[:WEAK]) * form(y, G[:WEAK, :WEAK], y)
        return UNIT**2 * v - (self.offsets - w @ self.weak_lines.T) @ m[:-1] - m[-1] * ((w * w).sum(1) - self.low**2)

    def cost(self, w):
        """Linear cost whose minimization maximizes the mean of values()."""
        y, _e, all_ = self.monomials(w)
        g, rest = np.zeros((N, N)), 1 - (y * y) @ self.d[:WEAK]
        g[:WEAK, :WEAK] = (y * rest[:, None]).T @ y / len(w)
        lam = (self.offsets - w @ self.weak_lines.T).mean(0) / UNIT**2
        return all_.T @ all_ / len(w), g, np.r_[lam, ((w * w).sum(1) - self.low**2).mean() / UNIT**2]

    def start(self):
        b, M, m = np.maximum(np.diag(self.B), 0.05), np.eye(T) * 0.05, np.zeros(len(self.offsets) + 1)
        M[range(1, 1 + N), range(1, 1 + N)] = 0.7 * b / H1**2
        G = np.diag(0.3 * b)
        self.lib.affine(self.handle, pointer(M), pointer(G), pointer(m))
        return [M, G, m, np.zeros((T, T)), np.zeros((N, N)), np.zeros(len(m))]

    def iterate(self, state, cost, steps, complete=False):
        cost = [np.ascontiguousarray(c, float) for c in cost]
        self.lib.iterate(self.handle, *map(pointer, state), pointer(self.weak), len(self.weak), *map(pointer, cost),
                         ctypes.c_double(1.0), ctypes.c_double(3e-4), steps, int(complete))  # fmt: skip

    def optimize(self, state, w, least, most, floor=None):
        """Iterate until the mean stops growing or every value exceeds the floor, then restore feasibility with fixed multipliers."""
        cost, means, done = self.cost(w), [], 0
        while done < most:
            self.iterate(state, cost, 80, complete=done == 0 and not state[3].any())
            done += 80
            v = self.values(state, w)
            means.append(v.mean())
            settled = done >= least and max(means[-3:]) - max(means[1:-3] + [-9]) < 5e-4 and means[-1] > max(means[1:]) - 1e-3
            if (settled or (floor and v.min() > floor)) and self.feasible(state) > 0:
                break
        state[2][:] = np.where(state[2] < 2e-4, 0, state[2])
        self.lib.freeze(self.handle, 1)
        for _ in range(6):
            self.iterate(state, cost, 80)
            if self.feasible(state) > 1.5e-4:
                break
        self.lib.freeze(self.handle, 0)
        return state

    def feasible(self, state):
        return min(np.linalg.eigvalsh(state[0])[0], 5 * np.linalg.eigvalsh(state[1])[0])


def encode(certificates):
    """The format read by check.stored."""
    il, ig = np.tril_indices(T), np.tril_indices(N)
    codes = [np.concatenate([np.rint(M[il] / STEP), np.rint(G[ig] / FINE)]).astype(np.int64) for M, G, _m in certificates]
    codes = np.array([np.where(v < 0, -2 * v - 1, 2 * v) for v in codes], dtype="<u4")
    planes = np.ascontiguousarray(codes.reshape(-1).view(np.uint8).reshape(-1, 4).T).tobytes()
    text = [" ".join([float(m[-1]).hex()] + [f"{j}:{float(x).hex()}" for j, x in enumerate(m[:-1]) if x > 0]) for _M, _G, m in certificates]
    return lzma.compress(f"{len(codes)} {STEP!r} {FINE!r}\n".encode() + planes + ("\n".join(text) + "\n").encode(), preset=6)


PROBLEM = None


def attempt(job):
    """One certificate for a set of points. Runs in a worker process."""
    global PROBLEM
    (label, shell, alpha, work), name, start, w, least, most, floor = job
    if PROBLEM is None:
        PROBLEM = Problem(label, shell, np.load(alpha), work)
    path = Path(work) / f"{start}.start"
    state = pickle.loads(path.read_bytes()) if start and path.exists() else PROBLEM.start()
    state = PROBLEM.optimize(state, w, least, most, floor)
    if name in ("whole", "inner"):
        (Path(work) / f"{name}.start").write_bytes(pickle.dumps(state))
    ok = PROBLEM.feasible(state) > 0
    if ok:
        np.savez(Path(work) / f"{name}.npz", M=state[0], G=state[1], m=state[2])
    return name, ok, PROBLEM.values(state, w)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("label", type=int)
    parser.add_argument("shell", type=int)
    parser.add_argument("work", type=Path)
    parser.add_argument("--majorants", type=Path)
    parser.add_argument("--start", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--hours", type=float, default=10)
    a = parser.parse_args()
    a.work.mkdir(parents=True, exist_ok=True)
    begin, rng = time.time(), np.random.default_rng(3)
    alpha = np.load(a.majorants) if a.majorants else check.majorants(a.label, a.shell)
    np.save(a.work / "majorants.npy", alpha)
    problem = Problem(a.label, a.shell, alpha, a.work)
    model, high = problem.model, problem.model.high
    case = (a.label, a.shell, str(a.work / "majorants.npy"), str(a.work))
    if a.start and not list(a.work.glob("c*.npz")):
        for i, (M, G, mu, pairs) in enumerate(check.decode(a.start.read_bytes()), 1):
            m = np.zeros(len(problem.offsets) + 1)
            m[-1] = mu
            for j, x in pairs:
                m[j] = x
            np.savez(a.work / f"c{i}.npz", M=M, G=G, m=m)
    say = lambda *t: print(f"{time.time() - begin:6.0f}s", *t, flush=True)
    valleys = np.array(model.valleys(rng, 12)[:4])[:, :WEAK]
    points = [valleys, model.weak_points(rng, 12000), model.weak_points(rng, 4000, size=0.8 * high)]
    points += [model.weak_points(rng, 250, v, r) for v in valleys for r in (0.05, 0.12)]
    extra = a.work / "extra.npy"
    points = np.concatenate(points + ([np.load(extra)] if extra.exists() else []))
    goal = np.r_[np.full(len(points) - (len(np.load(extra)) if extra.exists() else 0), 0.001), np.full(0, 0.0)]
    goal = np.r_[goal, np.full(len(points) - len(goal), 0.0032)]
    best, count = np.full(len(points), -9.0), 0

    def value(path, w):
        z = np.load(path)
        return problem.values([z["M"], z["G"], z["m"]], w)

    for path in a.work.glob("*.npz"):
        best = np.maximum(best, value(path, points))
        count = max(count, int(path.stem[1:]) if path.stem[1:].isdigit() else 0)
    with ProcessPoolExecutor(a.jobs) as pool:
        for name, start, use in [("whole", "", slice(4, 3004)), ("inner", "whole", None)]:
            w = points[use] if use else points[np.linalg.norm(points, axis=1) < problem.low][:3000]
            inside = best[np.linalg.norm(points, axis=1) < problem.low] if use is None else best
            if (a.work / f"{name}.npz").exists() or (use is None and (len(w) < 200 or (inside < 0.001).mean() < 0.02)):
                continue
            pool.submit(attempt, (case, name, start, w, 960, 2400, None)).result()
            best = np.maximum(best, value(a.work / f"{name}.npz", points))
            say(name, f"uncovered {(best < goal).mean():.4f}")
        width, tries, kept = 0.015, np.zeros(len(points), int), []
        while time.time() - begin < 3600 * a.hours:
            open_ = np.nonzero(best < goal)[0]
            if len(open_):
                # several disjoint clusters at a time, the largest first
                jobs, left = [], open_
                while len(left) and len(jobs) < a.jobs:
                    trial = rng.choice(left, min(150, len(left)), replace=False)
                    size = [0.25 * 0.6 ** tries[i] for i in trial]
                    number = [(np.linalg.norm(points[left] - points[i], axis=1) < r).sum() / (1 + 4 * tries[i]) for i, r in zip(trial, size)]
                    i, r = trial[int(np.argmax(number))], size[int(np.argmax(number))]
                    w = points[left][np.linalg.norm(points[left] - points[i], axis=1) < r][:1500]
                    inner = np.linalg.norm(w, axis=1).mean() < problem.low and (a.work / "inner.start").exists()
                    count += 1
                    jobs.append(pool.submit(attempt, (case, f"c{count}", "inner" if inner else "whole", w, 480 if inner else 320, 1600, 0.0038 if len(w) < 400 else 0.0015)))
                    left = left[np.linalg.norm(points[left] - points[i], axis=1) >= 1.3 * r]
                    tries[np.linalg.norm(points - points[i], axis=1) < 0.5 * r] += 1
                for job in jobs:
                    name, ok, _v = job.result()
                    if ok:
                        best = np.maximum(best, value(a.work / f"{name}.npz", points))
                goal[tries > 1] = np.minimum(goal[tries > 1], 0.001)
                say(f"{len(list(a.work.glob('*.npz')))} certificates, uncovered {(best < goal).mean():.5f}")
                continue
            # extend the last subset to one that is nearly as good on the sample as all certificates, prove it and try the cover
            paths = sorted(a.work.glob("*.npz"))
            sample = np.concatenate([points, model.weak_points(rng, 30000), model.weak_points(rng, 30000, size=0.85 * high)])
            table = np.array([value(p, sample) for p in paths])
            top, keep = table.max(0), [i for i, p in enumerate(paths) if p.name in kept]
            good = table >= np.minimum(0.6 * top, 0.004)
            left = (top > 0.0005) & ~good[keep].any(0)
            while left.any():
                keep.append(int(np.argmax((good & left).sum(1))))
                left &= ~good[keep[-1]]
            kept = [paths[i].name for i in keep]
            chosen = [np.load(paths[i]) for i in keep]
            data = encode([(z["M"], z["G"], z["m"]) for z in chosen])
            with TemporaryDirectory() as root:
                shell = check.Shell(a.label, a.shell, check.build(root), alpha)
                polynomials = [shell.prove(*c) for c in check.decode(data)]
                failed = check.attempt_cover(a.label, a.shell, polynomials, root, a.jobs, width)
            say(f"{len(keep)} of {len(paths)} certificates, open boxes at width {width}: {len(failed)}")
            if not len(failed):
                (a.work / "certificates.xz").write_bytes(data)
                say("COMPLETE", a.work / "certificates.xz")
                return
            if len(failed) < 40 and width > 0.002:
                width = 0.0018
            w = failed[rng.permutation(len(failed))[:400]] * high
            w = np.concatenate([w + s * rng.normal(size=w.shape) for s in (0, 0.004, 0.01)])
            w *= np.minimum(1, high * (1 - 1e-6) / np.linalg.norm(w, axis=1))[:, None]
            np.save(extra, np.concatenate([np.load(extra), w]) if extra.exists() else w)
            points, goal, tries = np.concatenate([points, w]), np.r_[goal, np.full(len(w), 0.0032)], np.r_[tries, np.zeros(len(w), int)]
            best = np.r_[best, np.max([value(p, w) for p in paths], axis=0)]


if __name__ == "__main__":
    main()
