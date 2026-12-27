"""One-sided interval exclusion by the stress spectrum. Chord entries use ordinary units."""

from pathlib import Path
import sys
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tube"))
from centers import read, dot
from kernel import A

sys.path.insert(0, str(ROOT))
from spectral.check import require

pairs = [(i, j) for i in range(25) for j in range(i + 1, 25)]


def upper(chords, vector):
    """Enclose z^T (L^2 - 11 L/4) z above. A negative result excludes the box."""
    require(len(vector) == 25, "vector length")
    z = list(map(A, vector))
    p = [A(0) for _ in z]
    for i, j in pairs:
        r = chords[i, j].mid()
        require(chords[i, j] > 0, "positive chord")
        h = (z[i] - z[j]) / r**3
        p[i] += h - z[i] / (2 * r)
        p[j] -= h + z[j] / (2 * r)
    gamma = A(11) / 4
    v = [2 * x - gamma * y for x, y in zip(p, z)]
    value = dot(p, p) - gamma * dot(p, z)
    bound = [A(0) for _ in z]
    for i, j in pairs:
        r = chords[i, j]
        w = (r - r.mid()).abs_upper()

        def variation(a, b):
            return w * ((b * r**2 - 3 * a) / r**4).abs_upper()

        diff = z[i] - z[j]
        bound[i] += variation(diff, z[i] / 2)
        bound[j] += variation(-diff, z[j] / 2)
        value += variation((v[i] - v[j]) * diff, (v[i] * z[i] + v[j] * z[j]) / 2)
    return (value + dot(bound, bound)).upper()


def exclusion(chords):
    """True only on a strict spectral rejection. Uses untrusted trial directions."""
    L = np.zeros((25, 25))
    for i, j in pairs:
        r = float(chords[i, j].mid())
        if not 0 < r <= 3:
            return False
        L[i, j] = L[j, i] = -(r**-3)
        L[i, i] += r**-3 - 0.5 / r
        L[j, j] += r**-3 - 0.5 / r
    w, p = np.linalg.eigh(L)
    for k in sorted(range(25), key=lambda j: abs(w[j] - 1.375)):
        if not 0 < w[k] < 2.75:
            continue
        z = [A(round(10**8 * float(v))) / 10**8 for v in p[:, k]]
        if upper(chords, z) < 0:
            return True
    return False


def baseline(chords):
    """The direct interval product L G, ignoring repeated appearances of variables."""
    T = [[A(1) for _ in range(25)] for _ in range(25)]
    W = [[A(0) for _ in range(25)] for _ in range(25)]
    for i, j in pairs:
        r = chords[i, j]
        T[i][j] = T[j][i] = 1 - r**2 / 2
        W[i][j] = W[j][i] = r**-3
    return all(
        0 in sum((T[i][j] * T[i][k] - T[j][k]) * W[i][j] for j in range(25) if i != j)
        for i in range(25)
        for k in range(25)
    )


def demo():
    # A fully specified 300-chord box about a realizable point of the sphere product.
    P = read(0)[0]
    X = []
    for a, b, c in P:
        p = [21 * a, 21 * b, 20 * c]
        X.append([z / dot(p, p).sqrt() for z in p])
    chords = {}
    for i, j in pairs:
        r = (2 - 2 * dot(X[i], X[j])).sqrt()
        h = A(1) / 100
        x = (r - h).lower().union((r + h).upper())
        chords[i, j] = x
        require(x > A(".62") and x < A("2.02"), "sample chord range")
    require(
        sum(1 / r.upper() for r in chords.values()) < A("243.812760299"),
        "energy interval",
    )
    require(baseline(chords), "natural interval equations")
    require(exclusion(chords), "spectral test")
    print(
        "All 625 direct LG intervals contain zero. The radius .010 chord box is excluded."
    )


if __name__ == "__main__":
    demo()
