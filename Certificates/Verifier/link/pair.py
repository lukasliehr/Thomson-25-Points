"""Numerical LP for a pair of marked vertices."""

from fit import mesh, np, LP, L, K, knots, U, linprog


def pairmat(h, D, mode):
    a = mesh(h, D)
    A = a * a
    B = np.roll(A, 1, 1)
    C = np.roll(A, 2, 1)
    K0 = (B + C - A) / (2 * np.sqrt(B * C))
    S = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
    q = S.sum(axis=1) - np.pi / 2
    angles = S.sum(axis=1)[:, None] - S
    F = 0.5 * (1 / a).sum(axis=1)
    G = 0.5 * LP(1 - A / 2, L)[:, :, 1:].sum(axis=1)
    w = np.maximum(0, 1 - abs(a[:, :, None] * 100 - knots) / 5)
    Z = w * K0[:, :, None]
    z = Z.sum(axis=1)
    n = L + 4 + 2 * K + 2
    rows = [
        np.c_[
            G,
            np.zeros(len(a)),
            np.ones(len(a)),
            np.zeros(len(a)),
            q,
            z,
            np.zeros_like(z),
            np.zeros((len(a), 2)),
        ]
    ]
    rhs = [F]
    for i in range(3):
        row = rows[0].copy()
        row[:, L + 2] = 0.5 * (
            (a[:, (i + 1) % 3] < D - 1e-10).astype(int)
            + (a[:, (i + 2) % 3] < D - 1e-10).astype(int)
        )
        row[:, L + 4 : L + 4 + K] = Z[:, i]
        row[:, L + 4 + K : L + 4 + K * 2] = z - Z[:, i]
        row[:, -2] = angles[:, i]
        rows.append(row)
        rhs.append(F)
        if mode != "none":
            row = row.copy()
            row[:, -2] = angles.sum(1) - angles[:, i]
            row[:, -1] = 1
            keep = (a[:, i] >= D - 1e-10) if mode == "long" else (a[:, i] <= D + 1e-10)
            rows.append(row[keep])
            rhs.append(F[keep])
    ds = np.linspace(0.925, 2, 3501)
    M = np.zeros((len(ds), n))
    M[:, :L] = LP(1 - ds * ds / 2, L)[:, 1:]
    M[:, L] = 1
    cost = np.r_[
        -12.5 * np.ones(L),
        231,
        46,
        2 if mode == "short" else 4,
        2 * np.pi,
        np.zeros(2 * K),
        4 * np.pi,
        0 if mode == "none" else 2,
    ]
    bounds = (
        [(0, None)] * L
        + [(None, None)] * 2
        + [(-3, 0), (None, None)]
        + [(0, None)] * (2 * K)
        + [(None, None)] * 2
    )
    return rows, rhs, M, 1 / ds, cost, bounds


def pairfit(h, D, m):
    rows, rhs, M, R, cost, bounds = pairmat(h, D, m)
    for it in range(80):
        if it:
            sol = linprog(
                -cost,
                A_ub=M,
                b_ub=R,
                bounds=bounds,
                method="highs",
                options={
                    "primal_feasibility_tolerance": 1e-9,
                    "dual_feasibility_tolerance": 1e-9,
                },
            )
            if not sol.success:
                raise RuntimeError(sol.message)
            x = sol.x
            delta = [a @ x - f for a, f in zip(rows, rhs)]
            if max(np.max(z) for z in delta) < 1e-8:
                break
        for j, (a, f) in enumerate(zip(rows, rhs)):
            ind = (
                np.arange(0, len(a), max(1, len(a) // 90))
                if not it
                else np.argpartition(delta[j], -12)[-12:]
            )
            M = np.vstack((M, a[ind]))
            R = np.r_[R, f[ind]]
    print(m, D, cost @ x - U, x[L + 2], flush=True)
    return x
