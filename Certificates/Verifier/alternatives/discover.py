"""Find reference points for local exclusions. No proof input other than the rounded output."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "graphs"))
import trial
import numpy as np
from scipy.spatial import ConvexHull


def refine(x):
    n = len(x)
    for _ in range(6):
        d = x[:, None, :] - x[None, :, :]
        d2 = np.sum(d * d, axis=2)
        np.fill_diagonal(d2, np.inf)
        h = d2**-0.5
        g = -np.einsum("ijk,ij->ik", d, h**3)
        T = np.zeros((n, 3, 2))
        T[:, 1:, :] = np.eye(2)[None] - np.einsum("ij,ik->ijk", x[:, 1:], x[:, 1:]) / (
            1 + x[:, :1, None]
        )
        T[:, 0, :] = -x[:, 1:]
        R = np.cross(x[:, None], T.transpose(0, 2, 1)).reshape(2 * n, 3)
        W = (
            np.einsum("ijk,ijl,ij->ijkl", d, d, 3 * h**5)
            - (h**3)[:, :, None, None] * np.eye(3)[None, None]
        )
        H = -W
        H[np.arange(n), np.arange(n)] = (
            W.sum(axis=1) - np.sum(g * x, axis=1)[:, None, None] * np.eye(3)[None]
        )
        H2 = np.einsum("ika,ijkl,jlb->iajb", T, H, T).reshape(2 * n, 2 * n) + R @ R.T
        G = np.einsum("ika,ik->ia", T, g).ravel()
        step = np.linalg.solve(H2, G).reshape(n, 2)
        x -= np.einsum("ika,ia->ik", T, step)
        x /= np.linalg.norm(x, axis=1, keepdims=True)
    fac = ConvexHull(x)
    print(
        0.5 * h.sum(),
        np.linalg.norm(G),
        np.linalg.eigvalsh(H2)[:5],
        np.sqrt(d2.min()),
        np.bincount(np.bincount(fac.simplices.ravel())),
    )
    return x


if __name__ == "__main__":
    words = trial.words()
    for i in [429, 6066, 9050, 443]:
        x = trial.fit(words[i])[-1]
        print("graph", i)
        if i in (9050,):
            x = trial.fit(words[i], release=True)[-1]
        x = refine(
            x @ np.linalg.qr(np.random.default_rng(42).standard_normal((3, 3)))[0]
        )
        z = x[:, 1:] / (1 + x[:, :1])
        np.savetxt(
            Path(__file__).with_name(f"trial_{i}.txt"),
            np.rint(z * 1e12).astype(int),
            fmt="%d",
        )
