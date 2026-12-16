"""Numerical mesh and common inputs for optional short-graph certificate searches."""

import os

for v in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
):
    os.environ[v] = "1"
import numpy as np, itertools
from scipy.optimize import linprog
from numpy.polynomial.legendre import legvander as LP

L = 13
knots = np.arange(75, 121, 5)
K = len(knots)
U = 243.812760299


def mesh(h=0.014, D=0.925):
    d = np.unique(np.r_[0.5838, np.arange(0.59, 1.175, h), 1.175, D, knots[:-1] / 100])
    a = np.array(list(itertools.combinations_with_replacement(d, 3)))
    x, y, z = a.T
    f = (x * x + y * y - z * z) ** 2 - 4 * x * x * y * y * (1 - z * z / (4 * 0.607**2))
    a = a[f <= 0]
    x, y, z = a.T
    fac = (
        0.607 * np.sqrt(4 * x * x * y * y - (x * x + y * y - z * z) ** 2) / (x * y * z)
    )
    b = a * fac[:, None]
    return np.vstack([a, b[(fac < 1 + 4 * h) & (b[:, 2] <= 1.175)]])
