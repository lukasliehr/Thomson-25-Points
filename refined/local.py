"""Partial matching tests in every shared four-anchor chart."""

import argparse, sys, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from completion.check import data, compile_test, frame_bound
from anchors.solver import (
    A,
    dot,
    centers,
    gauge,
    decode,
    magnitude,
    minus,
    require,
    fixed_box,
)
from anchors.balls import link, TARGET, bound
from anchors.box import enclose
from refined.geometry import read_cases


def choices(label):
    src = {0: 60, 1: 60, 429: 59, 6066: 1320}[label]
    cases, frame = read_cases(False)
    catalog = dict(
        (int(i), w)
        for i, w in map(
            str.split, (ROOT / "graphs/fullerenes.txt").read_text().splitlines()
        )
    )
    require(
        cases[src] == catalog[{0: 430, 1: 430, 429: 429, 6066: 6066}[label]],
        "reference ordering",
    )
    lines = (HERE / "choices.txt").read_text().splitlines()
    require(len(lines) == 14, "choice count")
    for s in lines:
        t = [frame[src].index(int(x)) for x in s.split()]
        yield tuple(zip(t[::2], t[1::2]))


def box_radius(P, M, q):
    _, t, z = gauge(P, M)
    b = 2 * q * q
    require(abs(t) + q < 1, "meridian")
    d = q * q / (1 - (abs(t) + q) ** 2)
    for row in z.values():
        u = dot(row, row)
        require(u > b, "stereographic row")
        d += 4 * b / ((1 + u) * (1 + (u.sqrt() - b.sqrt()) ** 2))
    return d.sqrt()


def solver(label, ax):
    P, *_ = centers.read(label)
    M = [p for a, p in ax]
    d = {(a, t): (2 - 2 * dot(P[a], P[t])).sqrt() for a, p in ax for t in M}
    score = sum(link(d[a, q], p == q) for a, p in ax for q in M)
    require(score < A(".46"), "reference matching")
    R = [A(int(float(d[a, p]) * 100) + 2) / 100 for a, p in ax]
    F = [
        [A(int(float(d[a, t]) * 100) - 1) / 100 if t != p else A(0) for t in M]
        for a, p in ax
    ]
    for i, (a, p) in enumerate(ax):
        for j, t in enumerate(M):
            require(d[a, t] < R[i] if p == t else d[a, t] > F[i][j], "reference bounds")
    frame, t, z = gauge(P, M)
    h = A(0, A(".0001"))
    Y = decode(frame, t + h, {j: [a + h, b + h] for j, (a, b) in z.items()})
    x, _, q = fixed_box(Y, ax, R, F)
    require(q < A(".725"), "contraction rate")
    trial = {i: [v / dot(y, y).sqrt() for v in y] for i, y in x.items()}
    y = enclose(Y, ax, trial)
    require(y is not None, "force inverse")
    err = (
        magnitude([v for j, u in {**Y, **trial}.items() for v in minus(u, P[j])]) + y[0]
    )
    require(err < A(TARGET[label]) / 10000, "classification")
    return q, err


def run(jobs):
    require(1 <= jobs <= 16, "jobs")
    records = []
    for label in [0, 1, 429, 6066]:
        P, *_ = centers.read(label)
        for k, ax in enumerate(choices(label), 1):
            q, d = solver(label, ax)
            orig = [p for a, p in ax]
            require(box_radius(P, orig, A(".0006")) < A(".0048"), "retained box")
            _, joint = bound(label, A("20"), A(".0048"), ax)
            require(joint < A(TARGET[label]) / 10000, "joint distance")
            rev = (label, k) == (429, 1)
            M = [a if rev else p for a, p in ax]
            R = 250 if rev else 535
            radius = A(R) / 10000
            trigger = frame_bound(label, M, radius)
            width = A(".003" if rev else ".0067")
            hd = box_radius(P, M, width)
            require(hd < radius, "box radius")
            records.append((label, k, data(label, M, R), q, d, hd, trigger))
    with TemporaryDirectory() as d:
        path = Path(d) / "cover"
        compile_test(path)

        def one(t):
            label, k, text, *_ = t
            p = subprocess.run(
                [path], text=True, input=text, capture_output=True, check=True
            )
            row = p.stdout.splitlines()[-1].split()
            require(list(map(int, row[:2])) == [label, 4], "cover label")
            return int(row[4])

        with ThreadPoolExecutor(jobs) as pool:
            counts = list(pool.map(one, records))
    for label in [0, 1, 429, 6066]:
        a = [t for t in records if t[0] == label]
        print(
            label,
            len(a),
            "maxima (diagnostic) rate, distance, box norm",
            *[max(float(x[j]) for x in a) for j in [3, 4, 5]],
        )
    print(
        "All",
        len(records),
        "partial matches and inverse boxes passed.",
        sum(counts),
        "visits",
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    run(p.parse_args().jobs)
