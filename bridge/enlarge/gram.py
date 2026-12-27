"""Matrix proof for a direct nonhomogeneous pair table."""
import ctypes
from pathlib import Path
import subprocess
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from wide import check, chart
from softplus.proof import A, Mat, encode, require

N, K = check.N, check.K


def library(work):
    lib = Path(work) / "general.so"
    subprocess.run(["g++", *check.FLAGS, "-shared", "-fPIC", str(HERE / "assemble.cpp"), "-o", str(lib)],
                   check=True)
    return ctypes.CDLL(str(lib.resolve()))


def windows(cap=610):
    """Set the nearest-chart weights before constructing models or shells."""
    chart.EDGES = {l: (475 if l < 2 else 456, cap if l < 2 else round(cap * 469 / 490)) for l in chart.LABELS}
    chart.lines.cache_clear()


class Shell(check.Shell):
    """Use the original Gram identity and matrix tests, replacing only the input polynomial."""

    def __init__(self, l, so, table):
        self.l, self.so = l, so
        self.low, self.high = chart.shells(l)[1]
        _, _, original, rows = chart.expansion(l)
        require(len(rows) == 300 * (8*N + 8))
        table = np.ascontiguousarray(table, dtype=float)
        require(table.shape == (300, 22) and np.isfinite(table).all())
        coeff = [[A(float(x)) for x in q] for q in table]
        energy, gx, normals, factors = A(0), [], [], []
        for p, c in enumerate(coeff):
            off = p * (8*N + 8)
            ui, vi, uj, vj = (rows[off+k*N:off+k*N+N] for k in range(4))
            f = [[x-y for x, y in zip(uj, ui)], [x-y for x, y in zip(vj, vi)],
                 [x+y for x, y in zip(uj, ui)], [x+y for x, y in zip(vj, vi)]]
            en = rows[off+8*N+4]
            energy += en * c[0]
            gx.append([en * c[1] * x for x in f[0]])
            normals.extend(f)
            factors.extend([[en * c[2+k] * x for x in f[k]] for k in range(4)])

        # Shell.prove multiplies these two fields by .8 and .3, respectively.
        self.energy = energy
        self.gradient = [sum(col) / A(".8") for col in zip(*gx)]
        self.hessian = (Mat(normals).transpose() * Mat(factors)) * (A(1) / A(".3"))
        self.C, self.Cr = np.empty((N,K)), np.empty((N,K))
        self.Q, self.Qr = np.empty((K,K)), np.empty((K,K))
        args = [encode(rows), table, self.C, self.Cr, self.Q, self.Qr]
        require(so.cartesian(*map(check.pointer, args)) == 1, "Cartesian expansion")

        h = 2 * np.maximum(.3*np.diag(check.numeric(original)), .3)
        h[:7] = 1.6
        self.sigma = np.round(check.UNIT * h**-.25, 12)
        self.d = np.array([check.down((A(float(x)) / self.high)**2) for x in self.sigma])


def state(file):
    """Numerical proposal in the scratch npz format. Pass the result through Shell.prove."""
    with np.load(file, allow_pickle=False) as data:
        lam = data["mu"]
        return data["M"], data["G"], float(lam[-1]), [(i, float(v)) for i, v in enumerate(lam[:-1]) if v > 0]
