"""Small fixed recipes for additional quartics. All proposals pass through the original matrix checker."""
import argparse
from copy import copy
import ctypes
import pickle
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from bridge.shells.schur import check, check_weights, reflected, SIGNS, CENTER, propose

NEAR = [
    np.array([.2027656, .196684, -.1313825, .3131933, -.0569554, .1503874, .0071958]),
    np.array([.1611817, -.2045024, .0762908, .3106323, .0241912, .1515514, -.0041056]),
]
SHIFT = [
    np.array([.202584, .1923643, -.1353412, .3065907, -.0524756, .1376021, .0055789]),
    np.array([.158963, -.192422, .079600, .310325, .026186, .140040, -.005599]),
]
# Integer weights, sign of target, target, added ball multiplier, starting line multipliers,
# coordinate ascent iterations, PSD moment iterations.
RECIPES = {
    0: [
        ({4: 353, 15: 59, 18: 412, 19: 135, 29: 41},
         -1, NEAR[0], .174692, [(1,.154489), (4,.225883)], 5, 500),
        ({2: 146, 8: 307, 13: 212, 16: 211, 36: 123},
         1, NEAR[0], .024472, [(0,.186136), (5,.259974)], 5, 500),
        ({4: 93, 15: 79, 18: 364, 19: 109, 29: 160, 54: 195},
         -1, SHIFT[0], 0., [(1,.084339), (4,.107881)], 5, 500),
        ({2: 235, 8: 105, 13: 222, 16: 131, 36: 307},
         1, SHIFT[0], 0., [(0,.10156), (5,.114019)], 5, 500),
        ({18: 1}, -1, NEAR[0], 0., None, 0, 0),
    ],
    1: [
        ({9: 28, 13: 11, 19: 137, 22: 343, 24: 143, 31: 338},
         -1, NEAR[1], 0., [(18,.008493)], 5, 500),
        ({18: 56, 21: 231, 29: 407, 34: 56, 41: 250},
         1, NEAR[1], .017657, [(19,.0104)], 5, 500),
        ({9: 117, 19: 93, 22: 661, 24: 105, 31: 25},
         -1, SHIFT[1], 0., [], 5, 500),
        ({3: 405, 21: 22, 29: 422, 41: 152},
         1, SHIFT[1], 0., [], 5, 500),
        ({0: 9, 17: 370, 22: 78, 24: 120, 26: 93, 31: 331},
         -1, CENTER[2], 0., None, 50, 0),
    ],
}


def mix(lookup, weights):
    total = sum(weights.values())
    parts = [(w / total, lookup[k]) for k, w in weights.items()]
    lam = {}
    for weight, cert in parts:
        for i, v in cert[3]:
            lam[i] = lam.get(i, 0.) + weight * v
    X, G, mu = [sum(w*c[k] for w, c in parts) for k in range(3)]
    return X, G, mu, sorted(lam.items())


def recipes(shell, lookup, cap=490):
    """Use the original shell (outer .490) here. Verify on capped(shell, cap)."""
    check.require(isinstance(cap, int) and 420 < cap <= 490)
    for weights, direction, point, radius, pairs, updates, steps in RECIPES[shell.l]:
        seed = mix(lookup, weights)
        if pairs is not None:
            seed = (*seed[:3], pairs)
        w = point if direction > 0 else point * np.array(SIGNS[shell.l])
        yield propose(shell, seed, w, updates, radius, steps, cap/1000)


def needed(label):
    return {i for weights, *_ in RECIPES[label] for i in weights}


def capped(shell, cap=490):
    """Comparison valid under |z| <= cap/1000. Keep normalization t=w/.49 for every polynomial."""
    check.require(isinstance(cap, int) and 420 < cap <= 490)
    check.require(shell.l in SIGNS and shell.high.contains(check.A(".49")))
    local = copy(shell)
    radius = check.A(cap) / 1000
    local.d = np.array([check.down((check.A(float(x)) / radius)**2) for x in shell.sigma])
    return local


def verified(shell, lookup, cap=490):
    """The full validation. For cap<490, the caller must restrict usage to the proved domain."""
    local = capped(shell, cap)
    out = []
    for cert in recipes(shell, lookup, cap):
        check_weights(*cert[2:])
        out.append(local.prove(*cert))
    return out


def evaluate(q, w):
    g = np.zeros(7)
    v = 0.
    for k, a in q.items():
        v += a * np.prod([w[i]/.49 for i in k])
        for t, i in enumerate(k):
            g[i] += a/.49 * np.prod([w[j]/.49 for j in k[:t]+k[t+1:]])
    return v, g


def report(label, so, dest, caps):
    shell = check.Shell(label, 1, so)
    lookup = {h: cert for h, cert in enumerate(check.stored(label, 1)) if h in needed(label)}
    for cap in caps:
        out = verified(shell, lookup, cap)
        for h, q in enumerate(out):
            test = reflected([q], SIGNS[label])[int(RECIPES[label][h][1] < 0)]
            v, g = evaluate(test, SHIFT[label])
            v0, _ = evaluate(test, CENTER[2*label])
            v1, _ = evaluate(test, NEAR[label])
            print(label, cap, h, "center", round(v0, 7), "near", round(v1, 7), "shift", round(v, 7),
                  "gradient norm", round(np.linalg.norm(g), 4), flush=True)
        with (dest / f"cap{cap}_{label}.pkl").open("wb") as stream:
            pickle.dump(out, stream)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--label", type=int, choices=[0, 1], action="append")
    parser.add_argument("--cap", type=int, action="append")
    parser.add_argument("--work", type=Path, default=Path("work/shells"))
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    lib = args.work / "certify.so"
    so = ctypes.CDLL(str(lib.resolve())) if lib.exists() else check.build(args.work)
    for label in args.label or (1, 0):
        report(label, so, args.work, args.cap or [490])
