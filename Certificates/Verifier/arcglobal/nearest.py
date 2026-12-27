"""Half-spaces from neighboring matched radial charts."""

import sys
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from softplus.domain import CUTOFF, norm, rotation, symmetries
from softplus.proof import A, Mat, base, centers, dot, require

WINDOW = {0: 350, 1: 350, 429: 335, 6066: 335}


def window(l):
    return A(WINDOW[l]) / 1000


def radius(l):
    return A(".984") * window(l)


def small(l):
    return A(CUTOFF[l]) / 10000


def check_gauge(l):
    symmetries(l)
    d = radius(l)
    K = window(l)
    # q=d^2/4, -log(1-q) <= q+q^2/(2-2q)
    q = d * d / 4
    require(d < K <= A(".35001") and K > A(".33"))
    require(4 * (q + q * q / (2 - 2 * q)) < A(".9835") * K * K)
    r = K - A("2e-6")
    require(r * r - r**4 / 8 > A(".9835") * K * K)
    den = A("1.90")
    require((25 - A("8.4")) / 2 - 5 * A(".4") / den > 7)
    require(4 / den + 2 / (den * den) < 3 and 2 / den + 2 / (den * den) < 2)
    require((3 * 5 + K) * A("1e-8") < A("2e-7"))
    require(A("3e-8") + A("1e-6") < A("2e-6"))
    require(A("1e-7") * K + A("1.00001") * A("2e-6") + A(".00001") * K < A(".0001"))
    require(2 * K * A("2e-6") < A(".00001"))


@lru_cache(maxsize=4)
def images(l):
    src = centers.read(l)
    P, T = src[:2]
    V = base(l)[0]
    out = []
    for row in (HERE / "aliases.txt").read_text().splitlines():
        p, k, m = row.split()
        if int(p) != l:
            continue
        k = int(k)
        require(k in WINDOW)
        Y = centers.read(k)[0]
        perm = [ord(c) - 97 for c in m]
        require(sorted(perm) == list(range(25)))
        Y = Mat([Y[i] for i in perm])
        Y = (Y * rotation(Y, Mat(P))).tolist()
        u = []
        for i, y in enumerate(Y):
            c = 1 + dot(P[i], y)
            require(c > 0)
            u.extend([2 * dot(T[j], y) / c for j in [2 * i, 2 * i + 1]])
        # Support inequality: <normal,s> + <a,w> <= b.
        z = (V.transpose() * Mat([[v] for v in u])).entries()
        m = max(norm(u[2 * i : 2 * i + 2]) for i in range(25))
        K = window(l)
        h = norm(z[2:])
        require(h > 0 and m * K < 4)
        cost = dot(u, u) + K * K * m * m / (4 - m * K) + A(".00001")
        if WINDOW[l] >= WINDOW[k]:
            cost += K * K - window(k) ** 2
        else:
            cost += (1 - (window(k) / K) ** 2) * small(l) ** 2
        out.append(([x / h for x in z[2:]], [x / h for x in z[:2]], cost / (2 * h)))
    require(out)
    return out


@lru_cache(maxsize=32)
def normals(l, j):
    if 0 <= j < len(images(l)):
        return images(l)[j]
    raise ArithmeticError("missing normal")
