"""Diagnostic fits for triangle and opposite diagonal inequalities. No proof results."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import json
import lzma
import subprocess
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from closing.search import search
from lens import union


def prepare(folder, ident, wide):
    folder.mkdir(parents=True, exist_ok=True)
    search.set_limits(wide)
    m = search.Map(ident, folder, None)
    (folder / "word").write_text(m.word)
    nb = m.word.split(",")
    pairs = sorted(combinations(range(25), 2), key=lambda p: chr(97 + p[1]) not in nb[p[0]])
    with (folder / "refs").open("w") as stream:
        for index, (label, letters) in enumerate(m.references):
            label = int(label)
            proj = np.array([[float(x.mid()) for x in row] for row in union.projector(label)])
            perm = [ord(c) - 97 for c in letters]
            vals = [22 - union.LIMITS[label] / 1e5] + [proj[perm[i], perm[j]] for i, j in pairs]
            print(*(f"{v:.17g}" for v in vals), file=stream)
            if ident == 60 and index == 0:
                assert label == 0
                x = np.array([[float(q.mid()) for q in row] for row in union.points(label)[0].tolist()])[perm]
                dist = np.array([np.linalg.norm(x[i] - x[j]) for i, j in pairs[:69]])
                for h in (.07, .1, .15):
                    box = np.clip(np.round(np.array([dist - h, dist + h]).T, 2), .58, 1.175)
                    np.savetxt(folder / f"box_{h}", box)
                for width in range(25, 71):
                    box = np.column_stack((np.floor((dist * 1000 - width) / 5),
                                           np.ceil((dist * 1000 + width) / 5))) / 200
                    np.savetxt(folder / f"box_w{width}", np.clip(box, .58, 1.175))
    row = m.leaves[0]
    weights = row[2:16].astype(float)
    beta = row[0] / 1e5 * weights / weights.sum()
    np.r_[row[16:] / search.SCALE, .05 * beta].tofile(folder / "seed")
    np.savetxt(folder / "box_all", np.tile([.58, 1.175], (69, 1)))
    with lzma.open(ROOT / "lens/open.jsonl.xz") as f:
        for entry in map(json.loads, f):
            if entry["map"] != ident:
                continue
            box = np.tile([.58, 1.175], (69, 1))
            for e, lo, hi in entry["cuts"]:
                box[e] = [lo / 1000, hi / 1000]
            np.savetxt(folder / ("box_" + entry["leaf"].split("_")[1]), box)


def parameters(name):
    """Estimate affine centers using the most recent smooth maxima as samples."""
    faces, non = np.loadtxt(str(name) + ".sel"), np.loadtxt(str(name) + ".non")
    incidents = defaultdict(list)
    for f in range(46):
        m = faces[faces[:, 0] == f]
        idx = m[0, 2::2].astype(int)
        s, w = m[:, 3::2], m[:, 1]
        w = w / w.sum()
        for j, k, h in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            a = s[:, j]
            b, c = 1 - s[:, h] ** 2 / 2, 1 - s[:, k] ** 2 / 2
            sign = 1 if idx[k] < idx[h] else -1
            u, v = (b + c) / np.sqrt(4 - a * a), sign * (b - c) / a
            n = sign * np.sqrt(1 - u * u - v * v)
            incidents[tuple(sorted(idx[[k, h]]))].append((idx[j], np.stack((u, v, n), axis=1), w, a, sign))

    def fit(a, y, p, x):
        t = np.column_stack([np.ones_like(a), a - x])
        return np.linalg.solve((t.T * p) @ t + np.diag([0, .001]), (t.T * p) @ y)

    angles = {}
    for z in range(231):
        m = non[non[:, 0] == z]
        pair = tuple(m[0, 2:4].astype(int))
        angles[pair] = (69 + z, 2 * np.arcsin(np.minimum(1, m[:, 4] / 2)), m[:, 1] / m[:, 1].sum())
    with open(str(name) + ".edges", "w") as f:
        for e, key in enumerate(sorted(incidents)):
            (j, A, p, a, _), (k, B, q, b, _) = sorted(incidents[key], key=lambda t: -t[-1])
            angles[key] = (e, 2 * np.arcsin(np.r_[a, b] / 2), .5 * np.r_[p, q])
            far = non[(non[:, 2] == min(j, k)) & (non[:, 3] == max(j, k))]
            x = (p @ a + q @ b) / 2
            ref_a, ref_b = fit(a, A, p, x), fit(b, B, q, x)
            mid = (ref_a + ref_b) / 2
            axis = ref_a[0] - ref_b[0]
            length = np.linalg.norm(axis)
            axis /= length
            center = (far[:, 1] @ far[:, 4] + length) * .5
            shift = (fit(a, A @ axis, p, x) - fit(b, -B @ axis, q, x)) / 2
            print(int(far[0, 0]), x, center, *mid.ravel(), *axis, *shift, file=f)
    triangles(name, angles)


def triangles(name, data):
    """Generate signed triangle prices with large estimated violations."""
    mean = {p: w @ a for p, (_, a, w) in data.items()}
    sd = {p: np.sqrt(w @ (a - mean[p]) ** 2 + 1e-4) for p, (_, a, w) in data.items()}
    found = []
    for vertices in combinations(range(25), 3):
        pairs = sorted(combinations(vertices, 2), key=mean.get)
        mu = np.array([mean[p] for p in pairs])
        for sign, target in ((np.array([1, 1, -1]), 0.), (np.array([-1, -1, -1]), -2 * np.pi)):
            gap = mu @ sign - target
            if gap > .14:
                continue
            centers = mu * sign - gap / 3
            if gap < .004:
                row = [(data[p][0], 1, sign[j], centers[j]) for j, p in enumerate(pairs)]
                found.append((-gap, 0, .025, row))
            for i in range(3):
                j, k = (i + 1) % 3, (i + 2) % 3
                r = np.clip(sd[pairs[j]] / sd[pairs[k]], .4, 2.5)
                for power in (1, 2):
                    best = None
                    for shift in (-.08, 0., .08):
                        cost, terms = 0., []
                        for h in range(3):
                            e, a, w = data[pairs[h]]
                            sg = -1 if i == h else 1
                            c = centers[h] + (shift if h == i else -shift / 2)
                            coef = -1. if i == h else 1. if power == 1 else 1 + (1 / r if h == j else r)
                            cost += coef * (w @ np.maximum(0., sg * (sign[h] * a - c)) ** power)
                            terms.append((e, coef, sg * sign[h], sg * c))
                        if best is None or cost < best[0]:
                            best = (cost, terms)
                    if best[0] < -1e-5:
                        scale = .04 if power == 1 else .13
                        found.append((-best[0] * scale / .025, power, scale, best[1]))
    found.sort(key=lambda t: -t[0])
    with open(str(name) + ".triangles", "w") as stream:
        print(min(512, len(found)), file=stream)
        for _, power, scale, terms in found[:512]:
            print(power, scale, *(v for row in terms for v in row), file=stream)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("boxes", nargs="*", default=["101100010", "11100100001", "0.1", "all"])
    parser.add_argument("--map", type=int, default=60)
    parser.add_argument("--wide", action="store_true")
    parser.add_argument("--virtual", action="store_true", help="use measured edges in arbitrary labels")
    parser.add_argument("--modes", type=int, nargs="+", default=[0, 1, 2, 3], choices=range(4))
    parser.add_argument("--reuse", action="store_true", help="reuse setup and baseline fits")
    parser.add_argument("--rounds", type=int, default=35)
    parser.add_argument("--steps", type=int, default=180)
    args = parser.parse_args()
    folder = args.work.resolve() / (str(args.map) + ("_wide" if args.wide else "_proved") + ("_virtual" if args.virtual else ""))
    folder.mkdir(parents=True, exist_ok=True)
    exe = folder / "experiment"
    subprocess.run(["g++", "-O3", "-std=c++20", "-ffast-math", "-march=native",
                    str(HERE / "experiment.cpp"), "-o", str(exe)], check=True)

    def run(start, key, box, mode, rounds, steps, first, last, prox):
        command = [exe, folder, start, key, "box_" + box, mode, rounds, steps, first, last, prox]
        subprocess.run(list(map(str, command)), check=True)

    if not args.reuse:
        prepare(folder, args.map, args.wide)
        run("seed", "warm", "all", 0, 50, 120, 2e-5, 1e-6, .01)
        run("warm", "all", "all", 0, 24, 140, 5e-6, 7e-7, .001)
    for box in args.boxes:
        if args.virtual:
            from support import plan
            assert args.map == 60 and box.startswith("w")
            disabled, lower = plan(int(box[1:]))
            with (folder / ("box_" + box + ".virtual")).open("w") as stream:
                print(len(disabled), *disabled, *lower, file=stream)
        if box != "all" and not args.reuse:
            run("all", box, box, 0, 30, 180, 1e-5, 8e-7, .001)
        parameters(folder / box)
        for mode in args.modes:
            run(box, box + "_m" + str(mode), box, mode, args.rounds, args.steps, 1e-5, 8e-7, .001)


if __name__ == "__main__":
    main()
