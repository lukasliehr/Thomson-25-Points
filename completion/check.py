"""Reconstruct unnamed points from support and force constraints on four references."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from anchors.balls import centers, TARGET, require
import subprocess as sp
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import argparse

S = 2**42
SEVEN = {
    0: [1, 4, 9, 11, 15, 21, 23],
    1: [1, 4, 9, 11, 15, 21, 23],
    429: [2, 4, 6, 17, 19, 21, 23],
    6066: [2, 4, 7, 14, 19, 21, 24],
}
EIGHT = {
    0: [1, 5, 10, 12, 15, 17, 19, 21],
    1: [1, 3, 5, 9, 11, 15, 21, 23],
    429: [1, 5, 10, 12, 15, 17, 20, 22],
    6066: [0, 8, 10, 12, 14, 16, 18, 23],
}


def data(label, M, rad):
    P, T, *_ = centers.read(label)
    vals = [label, len(M), rad, TARGET[label]]
    for i in range(25):
        vals.append(int(i in M))
        for row in [P[i], T[2 * i], T[2 * i + 1]]:
            for x in row:
                y = (x * S).mid()
                n = int(float(y))
                require(x * S > n - 3 and x * S < n + 3, "enclose coordinates")
                vals.extend([n - 3, n + 3])
    return " ".join(map(str, vals)) + "\n"


def compile_test(path):
    sp.run(
        ["g++", "-std=c++20", "-O3", ROOT / "completion/cover.cpp", "-o", path],
        check=True,
    )


SIX = {
    0: [2, 4, 7, 14, 18, 20],
    1: [2, 4, 7, 18, 20, 22],
    429: [1, 3, 9, 13, 16, 20],
    6066: [1, 3, 9, 14, 21, 24],
}
FIVE = {
    0: [2, 7, 14, 18, 20],
    1: [2, 5, 16, 18, 20],
    429: [3, 8, 13, 16, 19],
    6066: [1, 3, 9, 14, 21],
}
CASES = [
    (EIGHT, (400, 395, 365, 365)),
    (SEVEN, (535, 535, 480, 550)),
    (SIX, (608, 608, 608, 608)),
    (FIVE, (725, 725, 655, 725)),
]


def frame_bound(label, M, delta):
    from anchors.balls import Mat, eye, positive, A

    P, *_ = centers.read(label)
    Y = Mat([x for i, x in enumerate(P) if i not in M])
    s = A(2)
    positive(Y.transpose() * Y - eye(3) * s * s)
    require(delta < A(".08") and delta > 0, "small radius")
    return (s - delta / 2) * delta


def run(jobs):
    from fractions import Fraction as Q
    from anchors.balls import A

    h = Q(629, 1024)
    require(
        h * h > 2 * (1 - Q(".812")) and (1 - h * h / 4) * Q("1.056") ** 2 > 1,
        "cap constants",
    )
    require(1 - Q(1, 30) / Q(".5838") > Q(".94"), "chord ratio")
    require(
        6 * Q("31.2") / Q(".94") ** 4 + Q("3.5") * Q("19.6") / Q(".94") ** 2 < 322,
        "site Hessian",
    )
    require(1 <= jobs <= 16, "jobs")
    records = []
    for group, radii in CASES:
        require(set(group) == set(TARGET) and len(radii) == 4, "case list")
        for label, rad in zip((0, 1, 429, 6066), radii):
            M = group[label]
            trigger = frame_bound(label, M, A(rad) / 10000)
            records.append((label, M, rad, data(label, M, rad), trigger))
    with TemporaryDirectory() as d:
        path = Path(d) / "check"
        compile_test(path)

        def verify(record):
            label, M, rad, inp, trigger = record
            p = sp.run([path], text=True, input=inp, capture_output=True, check=True)
            last = p.stdout.splitlines()[-1].split()
            require(list(map(int, last[:3])) == [label, len(M), rad], "invocation")
            return int(last[4]), " ".join(last[:6]), float(trigger)

        with ThreadPoolExecutor(jobs) as pool:
            values = list(pool.map(verify, records))
        for _, s, t in values:
            print(s, "dot trigger (diagnostic)", t)
        print(
            len(values),
            "partial alignment tests passed in",
            sum(n for n, _, _ in values),
            "rectangle visits",
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=1)
    run(p.parse_args().jobs)
