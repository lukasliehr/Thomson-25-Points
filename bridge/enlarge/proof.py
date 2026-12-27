"""Evaluate and, on failure, locate a trial pair bound. Discovery only."""
import subprocess

from diagnose import *
from bridge.enlarge import verify
from softplus.proof import A


def build():
    verify.build(WORK)


def direct(m, alt):
    coefficients = taylor_coeff(m) - alt
    coefficients[:, 0] += 1.
    scale = SCALE**np.array([len(k) for k in KEYS])
    return coefficients / scale[None, :]


def one(l, p, cap, coeff, limit, detail=False):
    separation = chart.separations(l)[p]
    text = verify.row(p, A(cap)/1000, separation, coeff)
    ret = subprocess.run([str(WORK / "cartesian"), str(limit)], input=text, text=True, capture_output=True)
    if detail:
        return ret.stdout.strip(), np.fromstring(ret.stderr, sep=' ')
    return ret.stdout.strip()
