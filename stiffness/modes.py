"""Verify stiff subspaces on the four reference rotation slices."""

from pathlib import Path
import sys
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from chartplus.check import (
    centers,
    derivative,
    eye,
    A,
    numeric,
    midmat,
    positive,
    require,
)


def directions(H, R, tau):
    P = eye(50) - R * (R.transpose() * R).inv() * R.transpose()
    eigen, cols = np.linalg.eigh(numeric(P * H * P))
    n = int(np.sum(eigen > float(tau) + 0.0001))
    require(n > 0 and n <= 47)
    U = P * midmat(cols[:, -n:])
    # No accuracy assumption on eigenvalues or vectors.
    positive(U.transpose() * (H - eye(50) * tau) * U)
    return U


def check():
    for label in [0, 1, 429, 6066]:
        P, T, R, _, _ = centers.read(label)
        _, H, _, _ = derivative(P, T, R, label)
        U = directions(H, R, A("2.3"))
        require(U.ncols() >= 25)
        print("Label", label, "stiff", U.ncols(), "remaining", 47 - U.ncols())


if __name__ == "__main__":
    check()
