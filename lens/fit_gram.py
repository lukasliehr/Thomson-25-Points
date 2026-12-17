"""Optional proposal search for one first-harmonic certificate. Requires SciPy."""

import numpy as np
from lens import gram
from lens.union import projector, words


def propose(domain, record, q, steps):
    """Return integer multipliers only. The caller must pass them through gram.lower."""
    from scipy.optimize import minimize

    # Use the same graph order, 24-column factor and interval bounds as the checker.
    H = np.zeros((25, 25))
    total = sum(w for _, _, w in domain["matches"])
    for label, letters, weight in domain["matches"]:
        p = [ord(c) - 97 for c in letters]
        P = np.asarray(projector(label), dtype=float)
        H += (weight / total) * P[np.ix_(p, p)]
    payload = record[-1].split(b"\n", 1)[1]
    Y = np.frombuffer(payload, dtype="<i4", count=600).reshape(25, 24) / 2**26
    C = np.eye(25) - H + (Y @ Y.T) * (50000 / domain["b"])
    box = [(580, 1175)] * 69
    for edge, lo, hi in domain["cuts"]:
        box[edge] = (lo, hi)
    ranges = gram.intervals(words()[domain["map"]])
    lo, hi = np.array([box[t] if isinstance(t, int) else t for t in ranges]).T / 1000
    upper, lower = 1 - lo**2 / 2, 1 - hi**2 / 2
    i, j = np.array(gram.PAIRS).T
    # Smoothing applies only to discovery. The checker uses its own outward cap.
    cap = 25 / 3 + 0.202

    def objective(y, temperature):
        d, plus, minus = y[:25], y[25:325], y[325:]
        M = C.copy()
        M[np.diag_indices(25)] -= d
        M[i, j] += (plus - minus) / 2
        M[j, i] = M[i, j]
        eig, V = np.linalg.eigh(M)
        part = d.sum() - upper @ plus + lower @ minus
        if not temperature:
            return part + cap * np.minimum(eig, 0).sum()
        w = np.minimum(eig, 0) - temperature * np.log1p(np.exp(-abs(eig) / temperature))
        slope = cap / (1 + np.exp(np.clip(eig / temperature, -50, 50)))
        G = (V * slope) @ V.T
        grad = np.r_[1 - np.diag(G), G[i, j] - upper, lower - G[i, j]]
        return -(part + cap * w.sum()), -grad

    x = np.zeros(625)
    for budget in (steps, 245):
        for temperature in (0.0015, 0.0001, 0.000008):
            fit = minimize(
                objective,
                x,
                args=(temperature,),
                jac=True,
                method="L-BFGS-B",
                bounds=[(None, None)] * 25 + [(0, None)] * 600,
                options={"ftol": 1.0e-13, "maxiter": budget, "maxcor": 12},
            )
            x = fit.x
        if steps >= 245 or not -0.012 < objective(x, 0) - float(q) < 0.002:
            break
    z = [round(float(t) * 10**8) for t in x]
    result = z[:25]
    for k, (a, b) in enumerate(zip(z[25:325], z[325:])):
        if a != b:
            result.extend((k, a - b))
    return result
