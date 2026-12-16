"""Numerical LP for a joint bound on edge count and pairs of long sides."""

from boundary import boundary, np, linprog, U, L


def joint(h):
    rows, rhs, M, R, cost, bounds = boundary(h, 0.925, 28, 0)
    # Force the type-two price to be four times type one.
    relation = np.zeros((1, len(cost)))
    relation[0, L + 2] = 1
    relation[0, -1] = -4
    for it in range(80):
        if it:
            sol = linprog(
                -cost,
                A_ub=M,
                b_ub=R,
                A_eq=relation,
                b_eq=[0],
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
    print(h, cost @ x - U, x[L + 2], x[-1], flush=True)
    return x
