"""Projected stationary comparisons in a stereographic rotation slice."""

import ctypes
import sys
import time
from functools import lru_cache
from pathlib import Path

import numpy as np
from flint import acb

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from chartplus.check import (
    A,
    Mat,
    centers,
    cross,
    dot,
    eye,
    midmat,
    numeric,
    pairs,
    positive,
    require,
)
from softplus.reference import N, numerics, proposal, solve
from softplus.signed import SHELLS
from softplus.signed import verify as signed_check

indices = [(i, j) for i in range(N) for j in range(i, N)]
K = len(indices)
U = A("243.812760299")


@lru_cache(maxsize=4)
def base(label):
    P, T, R, *_ = centers.read(label)
    pp, tt = np.array(P, float), np.array(T, float)
    sign = None
    if label in [0, 1]:
        sign = np.loadtxt(HERE.parent / "chartplus" / f"axis{label}.txt") / 10**10
    else:
        sign = np.loadtxt(HERE / f"axis{label}.txt") / 10**11
    V, E = proposal(pp, tt, sign)
    pi = eye(50) - R * (R.transpose() * R).inv() * R.transpose()
    V = pi * midmat(V * 1.000002)
    gram = V.transpose() * V
    positive(gram - eye(N))
    positive(eye(N) * A("1.00001") - gram)
    # Freely chosen positive weights for the last 45 coordinates.
    weights = [A(round(float(x) * 100000)) / 100000 for x in E]
    require(min(weights[2:]) > 0)
    edges = []
    for i, j in pairs:
        c = dot(P[i], P[j])
        r = (2 - 2 * c).sqrt()
        require(abs(c) < 1)
        v = [x / (1 - c * c).sqrt() for x in cross(P[i], P[j])]

        def spin(k, v=v):
            return [
                acb(dot(T[h], cross(v, P[k])) / 2, dot(T[h], v) / 2)
                for h in [2 * k, 2 * k + 1]
            ]

        edges.append(
            (
                [2 * i, 2 * i + 1, 2 * j, 2 * j + 1],
                r,
                2 * (1 / (r * r) - A(1) / 4).sqrt(),
                spin(i) + [acb(0)] * 2,
                [acb(0)] * 2 + spin(j),
            )
        )
    return V, weights, edges, numerics(pp, tt, numeric(V))


def local(table, w):
    V, _weights, edges, model = table
    center = solve(model, list(map(float, w)))
    z = Mat([[x] for x in w] + [[A(float(v))] for v in center[2:]])
    q = (V * z).entries()
    d = [1 + (q[2 * i] * q[2 * i] + q[2 * i + 1] * q[2 * i + 1]) / 4 for i in range(25)]
    E = A(0)
    g = Mat(50, 1)
    H = Mat(50, 50)
    records = []
    for (i, j), (ids, r, cot, ui, uj) in zip(pairs, edges):
        t = [q[k] for k in ids]
        zi, zj = dot(t, ui), dot(t, uj)
        D = 1 + cot * (zj - zi) + zi * zj
        inv = (d[i] * d[j]).sqrt() / r / abs(D)
        B = [(x * (zj - cot) + y * (zi + cot)) / D for x, y in zip(ui, uj)]
        a = [x.real for x in B]
        b = [x.imag for x in B]
        n = [q[k] / (4 * d[k // 2]) for k in ids]
        m = n[:2] + [-x for x in n[2:]]
        E += inv
        for h, k in enumerate(ids):
            g[k, 0] += inv * (n[h] - a[h])
            for l, p in enumerate(ids):
                H[k, p] += inv * (
                    int(k == p) / (4 * d[k // 2])
                    - m[h] * m[l]
                    + 2 * a[h] * a[l]
                    - b[h] * b[l]
                    - ((ui[h] * uj[l] + ui[l] * uj[h]) / D).real
                    - n[h] * a[l]
                    - a[h] * n[l]
                )
        L = Mat(
            [
                [part(x) for x in u]
                for u in (ui, uj)
                for part in (lambda x: x.real, lambda x: x.imag)
            ]
            + [a, b, n, m]
        )
        records.append((ids, L, d[i], d[j], D, inv, r))
    return z, E, (V.transpose() * g).entries(), V.transpose() * H * V, records


def tail(x, s, psi, c):
    # Positive majorant for the stationary tail, split by powers of s.
    y0 = psi * s + s * s
    den = 1 - x - c * s * s
    require(den > 0 and x > 0 and s > 0 and 1 - 2 * y0 > 0)
    root = (1 - 2 * y0).sqrt()
    h = (2 - root) / den
    dh = ((psi * s + 2 * s * s) / root + (x + 2 * c * s * s) * h) / den
    m = 1 / (1 - x)
    nums = [
        A(1),
        psi,
        1 + psi * psi / 2,
        psi + psi**3 / 2,
        A(".5") + 3 * psi * psi / 2 + 5 * psi**4 / 8,
    ]
    rest = dh - 5 * h
    coeff = []
    for j in range(4):
        f = nums[j]
        b = c * nums[j - 2] if j >= 2 else A(0)
        t = (j - 5) * (f * m + b * m * m) + x * (f * m * m + 2 * b * m**3)
        rest -= s**j * t
        for k in range(5 - j):
            t += (5 - j - k) * (f + b * (k + 1)) * x**k
        coeff.append(t / (5 * x ** (4 - j)))
    rest += s**4 * (nums[4] + c * nums[2] + c * c)
    a, b0, g, b1 = coeff
    return a + b0 / 4, g + b0 + b1 / 4, rest / (5 * s**4) + b1


def encode(values):
    out = []
    for x in values:
        v = float(x)
        err = 2.0**-48 * max(1.0, abs(v))
        require(abs(x - A(v)) < A(err), "input rounding")
        out.extend((v, err))
    return np.array(out, dtype=np.float64)


def a_norm(M):
    B = M * M.transpose()
    # Analytic two-dimensional eigensolve.
    d = B[0, 0] - B[1, 1]
    h = B[0, 1]
    return (
        (B[0, 0] + B[1, 1] + (d.abs_upper() ** 2 + 4 * h.abs_upper() ** 2).sqrt()) / 2
    ).sqrt()


def sharp(r, x, y, original):
    if not y < A(".011"):
        return original
    for row in SHELLS:
        upper, X, _den, a, b, d = [A(t) / 1000 for t in row]
        if r < upper and x + y < X:
            v = (
                a,
                A("1.1") * b + (4 * X + 6 * y) * a,
                d + 5 * y + a * (4 * X * y + y * y) + 11 * b * y,
            )

            def score(v):
                return v[0] + A(".15") * v[1] + A(".025") * v[2]

            if score(v) < score(original):
                return v
    return original


def inputs(records, V, W, radius, scales, iscone):
    V0 = (V * W).tolist()
    V = V.tolist()
    M = Mat(N, N)
    for i, b in enumerate(scales):
        M[i, i] = b
    s = radius * A("1.00002") / A(8).sqrt()
    edges = []
    for ids, L, di, dj, D, inv, r in records:
        U = L * Mat([V0[k] for k in ids])
        B = Mat(L.tolist()[4:6]) * Mat([V[k] for k in ids])
        x = radius * min(a_norm(B).upper(), a_norm(B * M).upper())
        psi = (2 * ((di - 1) / di + (dj - 1) / dj)).abs_upper().sqrt()
        c = (di * dj).sqrt() / abs(D)
        coeff = tail(x, s, psi, c)
        if iscone:
            coeff = sharp(r, x, s * s, coeff)
        edges.extend(
            U.entries() + [1 / di, 1 / dj, (1 / D).real, (1 / D).imag, inv, *coeff]
        )
    require(len(edges) == 300 * (8 * N + 8))
    return encode(edges)


def square(M, radius, mu1, mu2, p, w):
    require(min(M) > A(".001") and 0 < mu1 < A(".49999") and 0 < mu2 < A(".49999"))
    mu = [x * (mu1 if i < 2 else mu2) for i, x in enumerate(M)]
    gamma = [A(".49999") * x - v for x, v in zip(M, mu)]
    power = [x**p for x in M]
    sums = [power[i] + power[j] for i, j in indices]
    splits = encode([x / (x + y) for x in power for y in sums])
    offsets = [
        (gamma[i] if i == j else (gamma[i] + gamma[j]) / 4) / (radius * radius)
        for i, j in indices
    ]
    factors = encode([1 / (4 * v) for v in mu] + [w] + offsets)
    return splits, factors


@lru_cache(maxsize=1)
def kernel(path):
    so = ctypes.CDLL(str(path))
    so.form.argtypes = [ctypes.c_void_p] * 5
    so.form.restype = ctypes.c_int
    so.verify.argtypes = [ctypes.c_void_p] * 3
    so.verify.restype = ctypes.c_int
    return so


def prove_gram(path, edges, splits, factors):
    so = kernel(path)
    out = np.empty((K, K), dtype=np.float64)
    errors = np.empty_like(out)
    arrays = (edges, splits, factors, out, errors)
    require(
        [x.size for x in arrays[:3]] == [600 * (8 * N + 8), 2 * N * K, 2 * (N + 1 + K)]
    )
    require(all(x.dtype == np.float64 and x.flags.c_contiguous for x in arrays))
    require(so.form(*(x.ctypes.data for x in arrays)) == 1, "Gram assembly")
    L = np.ascontiguousarray(np.linalg.cholesky(out - 0.0005 * np.eye(K)).T)
    require(L.shape == (K, K) and L.dtype == np.float64)
    require(
        so.verify(out.ctypes.data, errors.ctypes.data, L.ctypes.data) == 1,
        "Gram residual",
    )


def certify(path, label, params, verbose=True, small=False):
    # params: x,y,K,beta,eta,mu1,mu2,p,w, plus optional cone slope and tail reweighting.
    t = time.process_time()
    table = base(label)
    V, weights, _edges, _model = table
    x, y, K0, beta, eta, mu1, mu2, p, w, cone, prev, scale = [
        A(q) / 1000 for q in params
    ]
    z, E, g, H, records = local(table, [x, y])
    M = H * A(".6")
    iscone = params[9] > 0
    if small:
        credit = A({0: 0, 1: 212, 429: 1880, 6066: 5210}[label]) / 10**6
        if label:
            require(E - U > credit / 2 + A("1e-9"))
        else:
            require(sum(v * v for v in g).abs_upper() < A("1e-36"))
        M += eye(N) * (credit / (K0 * K0))
    scales = [A(1)] * N
    if iscone or small:
        if not small:
            signed_check()
        require(params[0] == params[1] == 0 and params[3] == 0)
        require((iscone and eta > 0) or (not iscone and params[4] == 0))
        for i in range(N):
            M[i, i] += eta * (cone if i < 2 else -weights[i])
        W = eye(N) * A("1.000002")
        L = [M[i, i].mid() - A(".000001") for i in range(N)]
        if params[10] > 0:
            require(0 < scale < 1)
            scales = [
                1 / (1 - scale * (prev if i < 2 else -weights[i]) / prev).sqrt()
                for i in range(N)
            ]
    else:
        require(beta > eta >= 0 and prev >= 0 and scale >= 0)
        if params[10] > 0:
            factor = (1 + scale * (prev / K0) ** 2).sqrt()
            scales = [
                factor if i < 2 else factor / (1 + scale * weights[i]).sqrt()
                for i in range(N)
            ]
        for i in range(N):
            M[i, i] += (beta if i < 2 else 0) - eta
        values, cols = np.linalg.eigh(numeric(M))
        W = midmat(cols * 1.000002)
        L = [A(float(q)) - A(".000001") for q in values]
    B = W.transpose() * M * W
    for i in range(N):
        B[i, i] -= L[i]
    positive(B)
    positive(W.transpose() * W - eye(N))
    positive(eye(N) * A("1.00001") - W.transpose() * W)
    rows = inputs(records, V, W, K0, scales, iscone and not small)
    splits, factors = square(L, K0, mu1, mu2, p, w)
    prove_gram(path, rows, splits, factors)
    ds = sum(x * x for x in z.entries()[2:]).abs_upper().sqrt()
    hs = sum(a * x * x for a, x in zip(weights[2:], z.entries()[2:])).abs_upper().sqrt()
    error = sum(x * x for x in g[2:]).abs_upper().sqrt()
    require(error < A("1e-9"))
    if iscone or small:
        require(sum(x * x for x in g).abs_upper() < A("1e-18" if label else "1e-36"))
        require(all(q == 0 for q in z.entries()))
    if verbose:
        print(
            "checked",
            label,
            params[:5],
            round(time.process_time() - t, 3),
            "seconds",
            flush=True,
        )
    return E, g[:2], ds, hs, weights


# The lower labels need one preliminary cone each. The two higher labels
# have sufficient energy credit for a direct quartic comparison.
INNER = {
    0: [
        [125, 120, 60, 370, 750, 480, 220, 0, 0],
        [125, 0, 40, 450, 700, 500, 0, 220, 308],
    ],
    1: [
        [131, 100, 70, 365, 750, 480, 250, 0, 0],
        [131, 0, 50, 430, 850, 500, 0, 250, 350],
    ],
    429: [[178, 0, 90, 325, 1000, 425, 0, 0, 0]],
    6066: [[198, 0, 50, 370, 800, 480, 0, 0, 0]],
}


def inner(path, label):
    from chartplus.check import BALL

    d = A(BALL[label]) / 1000
    prev = 0
    for radius, eta, m1, m2, p, w, rho, old, scale in INNER[label]:
        require(old == prev and d * d / (1 - d * d / 4) < (A(radius) / 1000) ** 2)
        params = [0, 0, radius, 0, eta, m1, m2, p, w, rho, old, scale]
        certify(path, label, params, False, small=True)
        prev = rho
    require(prev == 0)
    return len(INNER[label])
