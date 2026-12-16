"""Optional per-point alignment test on high IDs 59 and 60.

Prerequisites are the global inertia bound (tube/moments.py) and the
projection calculation in check.py --only alignment.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from focus.check import A, ROOT, LENGTH, SCALE, U, build, columns, read_units, require


def alignment_labels():
    _, data = read_units("alignment.xz")
    labels = {}
    for _ in range(int(data.readline())):
        i, p = data.readline().decode().split()
        labels[i] = p
        data.readline()
        data.read(4 * LENGTH)
    return labels


def point_estimate(inertia, spread, budget, target):
    q = A(25) / 3
    require(spread**2 > A(2) / 3 * inertia**2, "traceless operator bound")
    require(A(".348") ** 2 * A("8.29") > 1, "row leverage")
    require(A(".007") * (A("8.29").sqrt() + q.sqrt()) > A(".04"), "frame root")
    for j in range(1765):
        h = (q + spread).sqrt()
        l = (q - spread - A(j + 1) / 1000).sqrt()
        k = (h + l) / (2 * q.sqrt())
        radius = (budget - A(j) / 25000).sqrt() + A(".348") * (
            (h - l) / 2 + k * A(".007")
        )
        require(radius**2 - (1 - k) ** 2 < k * target**2, "individual displacement")


def joint_spread(budget=".29431", target=".566"):
    # Bound both extreme eigenvalues of X^T X simultaneously, given the
    # inertia estimate from rigorous/check.py. The 25 row prices are unchanged.
    q, M, spread = A(25) / 3, A(".425"), A(".348")
    require(spread**2 > A(2) / 3 * M**2 and spread < A(".35"), "operator bound")
    for t in range(35):
        a, b = A(t) / 100, A(t + 1) / 100
        upper = min(spread.upper(), ((b + (2 * M * M - 3 * a * a).sqrt()) / 2).upper())
        h = (q + upper).sqrt()
        for j in range(1765):
            l = (q - b - A(j + 1) / 1000).sqrt()
            k = (h + l) / (2 * q.sqrt())
            radius = (A(budget) - A(j) / 25000).sqrt() + A(".348") * (
                (h - l) / 2 + k * A(".007")
            )
            require(
                radius**2 - (1 - k) ** 2 < k * A(target) ** 2, "joint eigenvalue bound"
            )


def verify(jobs):
    header, data = read_units("rows.xz")
    H = columns()
    entries = list(map(int, header.split()))
    require(len(entries) == 625, "projection matrix")
    for i in range(25):
        for j in range(25):
            require(
                abs(H[i, j] - A(entries[25 * i + j]) / 10**9) < A("5.1e-10"),
                "projection entry",
            )
    require(2300 * 10**11 > 51 * SCALE, "interval radius")
    labels = alignment_labels()
    words = dict(
        l.split() for l in (ROOT / "enclosure" / "left.txt").read_text().splitlines()
    )
    records = {}
    require(int(data.readline()) == 50, "row count")
    for _ in range(50):
        i, p, m = data.readline().decode().split()
        require(i in {"59", "60"} and p == labels[i], "same reference matching")
        typ, b, k = data.readline().decode().split()
        mask = int(m)
        require(typ == "L" and (i, mask) not in records, "unique row")
        raw = data.read(4 * LENGTH)
        require(len(raw) == 4 * LENGTH, "row factors")
        records[i, mask] = f"{i} {words[i]} {p} {m} {b} {k}\n".encode() + raw
    require(
        not data.read()
        and set(records) == {(i, 1 << j) for i in ("59", "60") for j in range(25)},
        "coverage",
    )
    with TemporaryDirectory() as work:
        exe = build("rowproof.cpp", work)

        def run(chunk):
            part, keys = chunk
            path = Path(work) / str(part)
            path.write_bytes(header + b"".join(records[k] for k in keys))
            out = subprocess.check_output([exe, path], text=True)
            rows = [l.split() for l in out.splitlines()]
            require([(r[0], int(r[1])) for r in rows] == keys, "complete verification")
            for i, mask, b, v, k, _, count in rows:
                require(
                    (U - Fraction(int(v), SCALE)) * 1000 / int(b)
                    < Fraction(29431, 100000),
                    "row budget",
                )

        chunks = [(j, list(records)[j::jobs]) for j in range(jobs)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(run, chunks))
    point_estimate(A(5) / 6, A(".681"), A(".295"), A(".592"))
    # Conditional implications only. This file does not establish inertia < .45.
    point_estimate(A(".45"), A(".368"), A(".295"), A(".570"))
    point_estimate(A(".45"), A(".368"), A(".323"), A(".600"))
    joint_spread()
    print("With the independent inertia bound < .425 the maximum is < .566")
    print("430 and 429: all 50 checked rows imply maximum point displacement < .592")
    print("With the independent inertia bound < .45 the maximum is < .570")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    require(sys.byteorder == "little" and 1 <= args.jobs <= 32, "host and threads")
    verify(args.jobs)
