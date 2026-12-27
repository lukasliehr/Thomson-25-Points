"""Verify the larger neighborhoods of the four references. See README.md.

python -B bridge/cover/check.py --jobs N    full proof with the two supplementary covers
python -B wide/check.py --label 0 --shell 0  one shell
--part remainders | certificates             only one of the two halves
"""

import argparse
import ctypes
import itertools
import lzma
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from softplus.proof import A, Mat, U, encode, numeric, positive, require
from wide.chart import LABELS, WEAK, expansion, lines, radius, separations, shells

N, K = 47, 1128
T = 1 + N + K
UNIT, HEAD = 0.45, 0.35  # scaling of the stored matrices
DM = np.array([1.0 if i == j else np.sqrt(2) for i in range(N) for j in range(i, N)])
FLAGS = ["-std=c++20", "-O3", "-march=native", "-fno-fast-math", "-ffp-contract=off"]


def build(root):
    """Compile the three programs with ordinary binary64 arithmetic."""
    env = {**os.environ, "TMPDIR": str(root)}
    lib = Path(root) / "certify.so"
    subprocess.run(["g++", *FLAGS, "-fPIC", "-shared", str(HERE / "certify.cpp"), "-o", str(lib)], check=True, env=env)
    for name in ("remainder", "cover"):
        subprocess.run(["g++", *FLAGS, "-pthread", str(HERE / f"{name}.cpp"), "-o", str(Path(root) / name)], check=True, env=env)
    return ctypes.CDLL(str(lib))


def pointer(a):
    require(a.dtype == np.float64 and a.flags.c_contiguous)
    return a.ctypes.data_as(ctypes.c_void_p)


def up(x):
    return float(np.nextafter(float(x.upper()), np.inf))


def down(x):
    return float(np.nextafter(float(x.lower()), -np.inf))


def majorants(l, s):
    """Twelve coefficients for each of the 300 pairs."""
    data = np.frombuffer(lzma.decompress((HERE / "majorants.xz").read_bytes()), "<f8").reshape(4, -1, 300, 12)
    return np.ascontiguousarray(data[LABELS.index(l), s], float)


def remainders(l, s, root, pool):
    """Prove the majorants on the whole ball |z| <= outer radius of the shell."""
    K1 = shells(l)[s][1] * A("1.00001")
    alpha, inputs = majorants(l, s), []
    for p, (r, cot) in enumerate(separations(l)):
        row = [str(p), repr(down(cot)), repr(up(cot)), repr(up(K1 * K1 / 4)), repr(down((A(".5838") / r) ** 2))]
        inputs.append(" ".join(row + [repr(float(x)) for x in alpha[p]]) + "\n")

    def one(text):
        q = subprocess.run([str(Path(root) / "remainder")], input=text, capture_output=True, text=True)
        name, status, boxes, _depth = q.stdout.split()
        require(q.returncode == 0 and status == "VERIFIED" and name == text.split()[0], f"majorant {l} {s} {name}")
        return int(boxes)

    return sum(pool.map(one, inputs))


def stored(l, s):
    """Certificates of a shell: multipliers of the lines, mu, and the lower triangles of the two matrices."""
    return decode((HERE / "certificates" / f"{l}_{s}.xz").read_bytes())


def decode(data):
    raw = lzma.decompress(data)
    head, body = raw.split(b"\n", 1)
    count, step, fine = head.split()
    count, step, fine = int(count), float(step), float(fine)
    size = T * (T + 1) // 2 + N * (N + 1) // 2
    planes = np.frombuffer(body[: 4 * count * size], np.uint8).reshape(4, -1).T
    code = np.ascontiguousarray(planes).view("<u4").reshape(count, size).astype(np.int64)
    values = np.where(code & 1, -((code + 1) >> 1), code >> 1)
    rest = body[4 * count * size :].decode().splitlines()
    require(len(rest) == count)
    il, ig = np.tril_indices(T), np.tril_indices(N)
    for v, text in zip(values, rest):
        mu, *pairs = text.split()
        X, G = np.zeros((T, T)), np.zeros((N, N))
        X[il], G[ig] = v[: len(il[0])] * step, v[len(il[0]) :] * fine
        yield X + np.tril(X, -1).T, G + np.tril(G, -1).T, float.fromhex(mu), [
            (int(p.split(":")[0]), float.fromhex(p.split(":")[1])) for p in pairs
        ]


class Shell:
    """The comparison polynomial of one shell in ball arithmetic."""

    def __init__(self, l, s, so, alpha=None):
        self.l, self.so = l, so
        self.low, self.high = shells(l)[s]
        self.energy, self.gradient, self.hessian, rows = expansion(l)
        alpha = majorants(l, s) if alpha is None else np.ascontiguousarray(alpha, float)
        self.C, self.Cr, self.Q, self.Qr = np.empty((N, K)), np.empty((N, K)), np.empty((K, K)), np.empty((K, K))
        args = [encode(rows), alpha, self.C, self.Cr, self.Q, self.Qr]
        require(so.expansion(*map(pointer, args)) == 1, "expansion")
        h = 2 * np.maximum(0.3 * np.diag(numeric(self.hessian)), 0.3)
        h[:WEAK] = 1.6
        self.sigma = np.round(UNIT * h**-0.25, 12)
        self.d = np.array([down((A(float(x)) / self.high) ** 2) for x in self.sigma])

    def prove(self, X, G, mu, multipliers):
        """Prove one certificate. Returns the coefficients of its polynomial in w, lowered by all errors."""
        require(mu >= 0 and all(x > 0 for _j, x in multipliers))
        scale = np.r_[HEAD, np.full(N, 0.7071), 1 / DM]
        X = np.ascontiguousarray(UNIT**2 * X * scale[:, None] * scale[None, :])
        G = np.ascontiguousarray(UNIT**2 * G)
        con = self.energy - U - A("1e-9") + A(mu) * self.low**2
        lin = [A(".8") * x for x in self.gradient]
        for j, x in multipliers:
            a, n, b = lines(self.l)[j]
            con -= A(x) * b
            lin = [u + A(x) * v for u, v in zip(lin, a + n)]
        positive(Mat(G.tolist()))
        out, err = np.empty((T, T)), np.empty((T, T))
        poly, perr = np.empty(17**4), np.empty(17**4)
        B = encode((self.hessian * A(".3")).entries())
        ok = self.so.assemble(
            WEAK, pointer(self.sigma), pointer(encode([con])), pointer(encode(lin)), pointer(B),
            *map(pointer, (self.C, self.Cr, self.Q, self.Qr)), ctypes.c_double(mu),
            *map(pointer, (self.d, G, X, out, err, poly, perr)),
        )
        require(ok == 1, "assembly")
        least = np.linalg.eigvalsh(out)[0]
        L = np.ascontiguousarray(np.linalg.cholesky(out - 0.3 * least * np.eye(T)).T)
        require(self.so.residual(*map(pointer, (out, err, L))) == 1, "matrix")
        # change to the variables t=w/K and collect the errors on the unit ball
        R, coefficients, loss = float(self.high.mid()), {}, 1e-10
        for u in np.nonzero((poly != 0) | (perr > 1e-250))[0]:
            index = tuple(int(v) - 1 for v in (u // 4913, u // 289 % 17, u // 17 % 17, u % 17) if v)
            q = np.prod([R / self.sigma[i] for i in index])
            coefficients[index] = poly[u] * q
            loss += 1.001 * (perr[u] + 1e-14 * abs(poly[u])) * q
        coefficients[()] = coefficients.get((), 0.0) - loss
        return coefficients


def tensors(coefficients):
    """Symmetric derivative tensors at zero, as read by cover.cpp."""
    arrays = [np.zeros((WEAK,) * d) for d in range(5)]
    for index, v in coefficients.items():
        for i in set(index):
            v *= float(np.prod(np.arange(1, index.count(i) + 1)))
        for p in set(itertools.permutations(index)):
            arrays[len(index)][p] = v
    return np.concatenate([a.ravel() for a in arrays])


def halfspaces(l, high, *, base=None):
    """Lines and some sums of two, as rows a, b. Points with a.w-b > sqrt(K^2-|w|^2) admit no strong coordinates."""
    if base is None:
        base = lines(l)
    a, n, b = [np.array([[float(x.mid()) for x in (r[i] if i < 2 else [r[2]])] for r in base]) for i in range(3)]
    b, K0 = b[:, 0], float(high.mid())
    rng = np.random.default_rng(7)
    W = rng.normal(size=(30000, WEAK))
    W *= (K0 * rng.random(len(W)) ** (1 / WEAK) / np.linalg.norm(W, axis=1))[:, None]
    room = np.sqrt(np.maximum(0, K0**2 - (W * W).sum(1)))
    D, gram, chosen = W @ a.T - b, n @ n.T, set()
    x, y = np.triu_indices(14, 1)
    for d, r in zip(D, room):
        if 0 < d.max() <= r:
            top = np.argsort(-d)[:14]
            i, j = top[x], top[y]
            v = (d[i] + d[j]) / np.sqrt(np.maximum(1e-12, gram[i, i] + gram[j, j] + 2 * gram[i, j]))
            k = np.argmax(v)
            if v[k] > r:
                chosen.add((min(i[k], j[k]), max(i[k], j[k])))
    rows = [(r[0], r[2]) for r in base]
    for i, j in sorted(chosen):
        h = sum((p + q).abs_upper() ** 2 for p, q in zip(base[i][1], base[j][1])).sqrt().upper()
        rows.append(([(p + q) / h for p, q in zip(base[i][0], base[j][0])], (base[i][2] + base[j][2]) / h))
    out = []
    for a, b in rows:
        mid = [float(x.mid()) for x in a]
        slack = sum((x - A(m)).abs_upper() for x, m in zip(a, mid)) * high
        out.append(mid + [up(b + slack)])
    return np.array(out)


def run_cover(l, s, polynomials, root, threads, width):
    high = shells(l)[s][1]
    planes, path = halfspaces(l, high), Path(root) / f"cover{l}_{s}"
    head = [WEAK, up(high), len(planes), len(polynomials), width, threads]
    np.concatenate([head, planes.ravel(), *map(tensors, polynomials)]).astype("<f8").tofile(path)
    q = subprocess.run([str(Path(root) / "cover"), str(path), str(path) + ".open"], capture_output=True, text=True)
    require(q.returncode in (0, 1), "cover program")
    return q.returncode == 0, q.stdout.splitlines()[0], path


def cover(l, s, polynomials, root, threads, width=0.0018):
    done, text, _path = run_cover(l, s, polynomials, root, threads, width)
    require(done and text.endswith(" open 0"), f"uncovered boxes at {l} {s}: {text}")
    return text


def attempt_cover(l, s, polynomials, root, threads, width):
    """For the search: centers of open boxes in units of the radius, at most one for each top-level box."""
    done, _text, path = run_cover(l, s, polynomials, root, -threads, width)
    return np.fromfile(str(path) + ".open").reshape(-1, WEAK + 2)[:, :WEAK] if not done else np.zeros((0, WEAK))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--label", type=int, action="append", choices=LABELS)
    parser.add_argument("--shell", type=int, action="append")
    parser.add_argument("--part", choices=["remainders", "certificates"])
    a = parser.parse_args()
    cases = [(l, s) for l in a.label or LABELS for s in range(len(shells(l))) if a.shell is None or s in a.shell]
    with TemporaryDirectory() as root, ThreadPoolExecutor(a.jobs) as pool:
        so = build(root)
        for l, s in cases:
            start, low, high = time.time(), *shells(l)[s]
            text = f"Label {l} shell {float(low):.4f} to {float(high):.4f}:"
            if a.part != "certificates":
                print(text, "300 remainder majorants,", remainders(l, s, root, pool), "boxes,", f"{time.time() - start:.0f}s", flush=True)
            if a.part != "remainders":
                shell = Shell(l, s, so)
                polynomials = [shell.prove(*c) for c in stored(l, s)]
                print(text, len(polynomials), "matrix certificates,", cover(l, s, polynomials, root, a.jobs), f"{time.time() - start:.0f}s", flush=True)
    if a.part is None and a.label is None and a.shell is None:
        print("Verified radii", [(l, float(radius(l))) for l in LABELS], flush=True)


if __name__ == "__main__":
    main()
