"""Numerical LP for single and double incidences of long cut edges."""

from fit import mesh, np, LP, L, K, knots, U, linprog


def boundary(h, D, k1, k2):
    a = mesh(h, D)
    A = a * a
    B = np.roll(A, 1, 1)
    C = np.roll(A, 2, 1)
    K0 = (B + C - A) / (2 * np.sqrt(B * C))
    S = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
    q = S.sum(axis=1) - np.pi / 2
    F = 0.5 * (1 / a).sum(axis=1)
    G = 0.5 * LP(1 - A / 2, L)[:, :, 1:].sum(axis=1)
    w = np.maximum(0, 1 - abs(a[:, :, None] * 100 - knots) / 5)
    Z = w * K0[:, :, None]
    z = Z.sum(axis=1)
    n = L + 4 + 2 * K + 1
    rows = [
        np.c_[
            G,
            np.zeros(len(a)),
            np.ones(len(a)),
            np.zeros(len(a)),
            q,
            z,
            np.zeros_like(z),
            np.zeros(len(a)),
        ]
    ]
    rhs = [F]
    for i in range(3):
        for j in [1, 2]:
            if j == 1:
                J = np.flatnonzero(a[:, i] >= D - 1e-10)
            else:
                J = np.flatnonzero(
                    (a[:, (i + 1) % 3] >= D - 1e-10) & (a[:, (i + 2) % 3] >= D - 1e-10)
                )
            row = rows[0][J].copy()
            row[:, L + 2] = j == 2
            row[:, -1] = j == 1
            row[:, L + 4 : L + 4 + K] = Z[J, i] if j == 2 else z[J] - Z[J, i]
            row[:, L + 4 + K : L + 4 + K * 2] = z[J] - Z[J, i] if j == 2 else Z[J, i]
            rows.append(row)
            rhs.append(F[J])
    J = np.flatnonzero(a[:, 0] >= D - 1e-10)
    row = rows[0][J].copy()
    row[:, L + 2] = 2.7
    row[:, L + 4 : L + 4 + K] = 0
    row[:, L + 4 + K : L + 4 + K * 2] = z[J]
    rows.append(row)
    rhs.append(F[J])
    ds = np.linspace(0.925, 2, 3501)
    M = np.zeros((len(ds), n))
    M[:, :L] = LP(1 - ds * ds / 2, L)[:, 1:]
    M[:, L] = 1
    cost = np.r_[-12.5 * np.ones(L), 231, 46, k2, 2 * np.pi, np.zeros(2 * K), k1]
    bounds = (
        [(0, None)] * L
        + [(None, None)] * 2
        + [(0, None), (None, None)]
        + [(0, None)] * (2 * K)
        + [(0, None)]
    )
    return rows, rhs, M, 1 / ds, cost, bounds


def bfit(h, D, k, m):
    rows, rhs, M, R, cost, bounds = boundary(h, D, k, m)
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
    print(k, m, D, cost @ x - U, x[L + 2], x[-1], flush=True)
    return x
