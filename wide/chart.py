"""Charts, shells and inequalities from neighboring copies for the larger neighborhoods."""

import sys
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from arcglobal.nearest import radius as old_radius
from softplus.domain import norm, rotation
from softplus.proof import A, Mat, base, centers, dot, pairs, require

LABELS = (0, 1, 429, 6066)
WEAK = 7  # explicit coordinates
# Bounds for the norm of the 47 chart coordinates, in thousandths: the edges of the shells. The last one belongs to the new ball.
EDGES = {0: (420, 490), 1: (420, 490), 429: (402, 469), 6066: (402, 469)}


def window(l):
    return A(EDGES[l][-1]) / 1000


def radius(l):
    """Radius of the new ball: a point at distance d has a chart of norm at most d/sqrt(1-d^2/4)."""
    K = window(l)
    return K / (1 + K * K / 4).sqrt()


def kappa2(l):
    """The largest value of the normalized objective -4 log prod (1+p_i.x_i)/2 in the ball."""
    K = window(l)
    return 4 * (1 + K * K / 4).log()


def shells(l):
    """Pairs of a lower and an upper bound of |z| in the shells."""
    low = [old_radius(l) / A("1.00001")] + [A(e) / 1000 for e in EDGES[l][:-1]]
    return list(zip(low, [A(e) / 1000 for e in EDGES[l]]))


def aliases(l):
    rows = []
    for row in (HERE / "aliases.txt").read_text().splitlines():
        p, k, m = row.split()
        if int(p) == l:
            rows.append((int(k), m))
    return rows


@lru_cache(maxsize=4)
def lines(l):
    """Inequalities a.w + n.s <= b with |n| <= 1, one for each listed copy of a reference."""
    P, T = centers.read(l)[:2]
    V = base(l)[0].transpose()
    K, out = window(l), []
    for k, m in aliases(l):
        Y = centers.read(k)[0]
        perm = [ord(c) - 97 for c in m]
        require(k in LABELS and sorted(perm) == list(range(25)))
        Y = Mat([Y[i] for i in perm])
        Y = (Y * rotation(Y, Mat(P))).tolist()
        u = []
        for i, y in enumerate(Y):
            c = 1 + dot(P[i], y)
            require(c > 0)
            u.extend([2 * dot(T[j], y) / c for j in [2 * i, 2 * i + 1]])
        z = (V * Mat([[v] for v in u])).entries()
        size = max(norm(u[2 * i : 2 * i + 2]) for i in range(25))
        h = norm(z[WEAK:])
        require(h > 0 and size * K < 4)
        cost = dot(u, u) + K * K * size * size / (4 - size * K)
        ratio = kappa2(k) / kappa2(l)
        if EDGES[k][-1] <= EDGES[l][-1]:
            cost += (1 - ratio) * kappa2(l)
        else:
            cost += (1 - ratio) * old_radius(l) ** 2
        out.append(([x / h for x in z[:WEAK]], [x / h for x in z[WEAK:]], cost / (2 * h)))
    return out


@lru_cache(maxsize=4)
def expansion(l):
    """Energy, gradient and Hessian at the reference, and the linear forms of every pair."""
    V, _weights, edges, _model = base(l)
    rows_of_V = V.tolist()
    one, zero = A(1), A(0)
    E, g, H, rows = A(0), Mat(50, 1), Mat(50, 50), []
    for ids, r, cot, ui, uj in edges:
        inv = 1 / r
        E += inv
        form = [cot * (y - x) for x, y in zip(ui, uj)]
        a, b = [x.real for x in form], [x.imag for x in form]
        for h, p in enumerate(ids):
            g[p, 0] -= inv * a[h]
            for c, q in enumerate(ids):
                H[p, q] += inv * (
                    A(int(p == q)) / 4 + 2 * a[h] * a[c] - b[h] * b[c]
                    - (ui[h] * uj[c] + ui[c] * uj[h]).real
                )
        parts = [[part(x) for x in u] for u in (ui, uj) for part in (lambda x: x.real, lambda x: x.imag)]
        forms = Mat(parts + [a, b] + [[zero] * 4] * 2) * Mat([rows_of_V[p] for p in ids])
        # the site factors, the complex factor 1/D, the pair energy and three unused remainder coefficients
        rows.extend(forms.entries() + [one, one, one, zero, inv, zero, zero, zero])
    require(len(edges) == len(pairs) == 300)
    return E, (V.transpose() * g).entries(), V.transpose() * H * V, rows


def separations(l):
    """Reference chords and the coefficients b in A=b(u_j-u_i)."""
    return [(r, cot) for _ids, r, cot, _ui, _uj in base(l)[2]]
