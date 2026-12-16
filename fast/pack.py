"""Optional SVD compression of numerical factors for exact integer replay."""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np


def reduce(raw, precision):
    x = np.asarray(raw).copy()
    if precision:
        y = x[:5200].reshape(13, 25, 16)
        u, s, _ = np.linalg.svd(y, full_matrices=False)
        y[:] = u * s[:, None, :]
        y[:, :, 1:] = np.rint(y[:, :, 1:] * (1 << (precision - 2))) / (
            1 << (precision - 2)
        )
        low = s < 0.0002
        y[:] = np.where(low[:, None, :], 0, y)
        x = np.rint(x * (1 << precision)) / (1 << precision)
    return np.rint(x * (1 << 22)).astype("<i4")
