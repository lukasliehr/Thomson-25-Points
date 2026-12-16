"""Euclidean stopping regions in the 21 normalized complex coordinates."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from center.omitbox import A, centers, force, magnitude, dot, pairs, stereo, require
from chartplus.check import BALL

ANCHOR = {
    0: (1, 6, 16, 20),
    1: (10, 11, 13, 15),
    429: (5, 6, 2, 18),
    6066: (2, 8, 12, 15),
}


def bound(label, delta):
    a, p, b, c = ANCHOR[label]
    P, T, *_ = centers.read(label)
    z, (_, scale, _, _, _, _) = stereo(P, T, a, b, c, p)
    free = list(z)
    ids = range(25)
    R = 2 * magnitude(scale) * delta
    distances = {
        (i, j): (2 - 2 * dot(P[i], P[j])).sqrt() for i in ids for j in ids if i != j
    }
    potentials = [sum(1 / distances[i, j] for j in ids if i != j) for i in ids]
    forces = [magnitude(force(P[i], [P[j] for j in ids if j != i])) for i in ids]
    require(all(distances[a, k] > R for k in free), "retained segment")
    eps = forces[a] + 2 * R * sum(1 / (distances[a, k] - R) ** 6 for k in free).sqrt()
    r = distances[a, p]
    h = (1 - r * r / 4).sqrt() / (r * r) - eps
    require(h > 0)
    top = (2 / (A(1) / 4 + (A(1) / 16 + 4 * h * h).sqrt())).sqrt()
    require(top < A(".75"), "anchor chord")
    d = (r * top) ** A("1.5") * eps
    total = (d * d + R * R).sqrt()
    one = A(21).sqrt() * R + d
    base = magnitude([sum(x) for x in zip(*P)])
    J = magnitude(
        [
            dot(i, j) - A(int(k == l)) * 25 / 3
            for k, i in enumerate(zip(*P))
            for l, j in enumerate(zip(*P))
        ]
    )
    require(base + one < A(".017"), "centroid")
    require(J + 2 * A("2.9") * total + total * total < A(".206"), "inertia")
    require(J + 25 / A(3) < A("2.9") ** 2, "frame")
    require(d < 1, "minor arc")
    arc = d / (1 - d * d / 4).sqrt()
    lower = {(i, j): r - arc - R * 2 for (i, j), r in distances.items()}
    require(all(x > A(".58") for x in lower.values()), "separation")
    V = max(sum(1 / lower[i, j] for j in ids if i != j).upper() for i in ids)
    require(V < A("20.6"), "potentials")
    grad = forces[p] + 2 * R * sum(1 / lower[p, k] ** 6 for k in free).sqrt()
    # The p-th Hessian with the retained points fixed in the trial.
    H = [[A(0) for _ in range(3)] for _ in range(3)]
    y = [x + A(0, arc.upper()) for x in P[p]]
    for j in ids:
        if j == p:
            continue
        x = [v + A(0, R.upper()) for v in P[j]] if j in free else P[j]
        t = dot(x, y)
        require(t < 1, "Hessian denominator")
        q = (2 - 2 * t).sqrt()
        u = [a - t * b for a, b in zip(x, y)]
        for k in range(3):
            for l in range(3):
                H[k][l] += 3 * u[k] * u[l] / q**5 - int(k == l) * t / q**3
    op = max(sum(x.abs_upper() for x in row).upper() for row in H)
    g = grad + op * arc
    require(g < A(".1"), "missing force")
    # Chord gradient bound using the potential difference on each pair.
    g0 = magnitude([dot(col, potentials) / 2 for col in zip(*P)])
    L = [
        potentials[i] / 2 + sum(1 / lower[i, j] ** 2 for j in ids if i != j)
        for i in ids
    ]
    rho = (g0 + L[p] * d + R * sum(L[i] ** 2 for i in free).sqrt()) / 29
    target = total + A(105).sqrt() * rho
    require(target < A(BALL[label]) / 1000, "local bound")
    return z, target


SCALE = 10**5
RADII = {0: 71, 1: 56, 429: 62, 6066: 54}


def accepts(box, label):
    """Sufficient for the ordered normalization ANCHOR[label] only."""
    z, _ = bound(label, A(RADII[label]) / SCALE)
    require(box.keys() == z.keys(), "42-coordinate labeling")
    require(all(len(row) == 2 for row in box.values()), "complex coords")
    return (
        magnitude([box[k][i] - z[k][i] for k in z for i in [0, 1]])
        < A(RADII[label]) / SCALE
    )


if __name__ == "__main__":
    for label in ANCHOR:
        z, t = bound(label, A(RADII[label]) / SCALE)
        require(
            accepts(
                {k: [v + A(0, A(".00008")) for v in row] for k, row in z.items()}, label
            )
        )
        print(
            "42-coordinate ball",
            label,
            "radius",
            RADII[label],
            "/ 100000, aligned distance below",
            t,
        )
