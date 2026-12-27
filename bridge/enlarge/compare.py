"""Numerical cross-check of direct polynomial, matrix expansion and discovery arithmetic."""
from pathlib import Path
import tempfile
import numpy as np
from sdp import loss_from_table, model, polynomial
from bridge.enlarge import gram, verify
from wide import chart, check


def compare(label, so):
    rng = np.random.default_rng(59)
    m = model(label,610)
    table = verify.table(label)
    loss = loss_from_table(m, table)
    p = polynomial(m, loss)
    sh = gram.Shell(label, so, table)
    errors = []
    i, j = np.triu_indices(47)
    g = np.array(sh.gradient, float)
    H = check.numeric(sh.hessian)
    for _ in range(50):
        z = rng.normal(size=47)
        z *= rng.uniform(m.low, m.high) / np.linalg.norm(z)
        h = (2. - (i == j)) * z[i] * z[j]
        value = float(sh.energy) - 243.812760299
        value += .8 * g@z + .3 * z@H@z + z@sh.C@h + h@sh.Q@h
        errors.append(abs(value - p.energy(z)[0]))
    check.require(max(errors)<1.e-10)
    print(label, "largest numerical discrepancy", max(errors), flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        so = gram.library(work)
        for label in chart.LABELS:
            compare(label, so)
