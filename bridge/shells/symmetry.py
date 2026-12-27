"""Reflected inequalities for the two outer shells. See README.md for the rotation argument."""

import sys
from functools import lru_cache
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from softplus.domain import A, Mat, base, centers, eye, norm, numeric, permutations, positive, require, rotation
from wide.chart import lines, window
from wide.check import up

SIGNS = {0: (-1, -1, -1, 1, -1, 1, 1), 1: (-1, -1, 1, -1, 1, -1, -1)}
R = A(".49")


@lru_cache(maxsize=2)
def certify(label):
    """Check near symmetry of the reference, entire 47-column frame and alias constraints."""
    require(label in SIGNS and window(label).contains(R))
    P, T = centers.read(label)[:2]
    V = base(label)[0]
    perm = permutations(label)[1]
    require(sorted(perm) == list(range(25)))
    M, N = Mat(P), Mat([P[i] for i in perm])
    Q = rotation(N, M)
    positive(eye(3) * A("8.4") - M.transpose() * M)
    positive(V.transpose() * V - eye(47) * A("1.000003"))
    require(norm((N * Q - M).entries()) < A("6e-12"))
    # Column-wise ambient tangent fields. The signs are proposals only.
    signs, error = [], []
    for j in range(47):
        B = Mat([[sum(V[2*i+k, j] * T[2*i+k][a] for k in range(2))
                  for a in range(3)] for i in range(25)])
        C = Mat([B.tolist()[i] for i in perm]) * Q
        sign = 1 if norm((C - B).entries()) < A(1) else -1
        signs.append(sign)
        error.extend((C - B * sign).entries())
    require(tuple(signs[:7]) == SIGNS[label] and norm(error) < A("3.1e-9"))
    rows = [a + n + [b] for a, n, b in lines(label)]
    proposed = numeric(Mat(rows))
    for row in rows:
        signed = [x * d for x, d in zip(row, signs + [1])]
        i = np.linalg.norm(proposed - np.array(signed, float), axis=1).argmin()
        require(norm([x - y for x, y in zip(signed, rows[i])]) < A("1e-9"))
        require(norm(row[:-1]) < 8)
    return SIGNS[label]


def check_weights(mu, multipliers):
    """Upper bound on the loss from the reflected shell and alias multipliers."""
    require(0 <= mu <= 1)
    require(sum(A(float(lam)) for _j, lam in multipliers) < 5)


def reflected(polynomials, signs, fold=True):
    """Return original and reflected inequalities, both valid in the folded half-ball if fold."""
    require(tuple(signs) in SIGNS.values())
    original, mirror = [], []
    for p in polynomials:
        # The lowered q from wide.check.Shell.prove is a polynomial with binary64 coefficients.
        lip = sum(A(float(abs(v))) * len(k) for k, v in p.items())
        loss = max(3e-6, up(A("1.1e-7") + A("2e-9") / R * lip))
        q = p.copy()
        q[()] = float(np.nextafter(q[()] - loss, -np.inf))
        original.append(q if fold else p)
        mirror.append({k: (-v if sum(signs[i] < 0 for i in k) % 2 else v) for k, v in q.items()})
    return original + mirror


def folded_lines(label):
    """Original inequalities (2) with a 2e-9 allowance for folding. Nonnegative sums are permitted."""
    certify(label)
    return [(a, n, b + A("2e-9")) for a, n, b in lines(label)]


if __name__ == "__main__":
    for label in SIGNS:
        print("Verified reflected chart", label, certify(label))
