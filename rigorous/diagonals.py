"""Combine prices for complementary triangulations at each of eight common chord lengths."""

from concurrent.futures import ThreadPoolExecutor
from itertools import accumulate
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "facets"))
from verify import REFERENCE, flips, pairs, coverage, require

N = 50
DEN = 16


def parse(row, record=None):
    fields = list(map(int, row.split()))
    require(len(fields) == 3 + 8 * (N + 1), "number of diagonal prices")
    if record is not None:
        require(
            fields[:2] == list(map(int, record.split(b"\n", 1)[0].split()[:2])),
            "wrong record",
        )
    table = {}
    for i in range(3, len(fields), N + 1):
        key = fields[i]
        require(key not in table, "duplicate chord")
        table[key] = fields[i + 1 : i + 1 + N]
    return fields[2], table


def limits(first, second):
    a, p = first
    b, q = second
    require(p.keys() == q.keys() and len(p) == 8, "complementary chord lists")
    # Use equal weights for two aggregate tests. h majorizes the statistic
    # (in units of 1/1000 for lengths, 1/10^6 for squared errors) on a bin.
    start = DEN * 2438127603 * (1 << 42) - (8 * a + 8 * b) * 10**7
    z = [[10**7 * (8 * x + 8 * y) for x, y in zip(p[e], q[e])] for e in p]
    lengths = [930 + 5 * k for k in range(N)]
    squares = [max((r - 1000) ** 2, (r - 1005) ** 2) for r in lengths]
    for h, w, cap in [(lengths, 151 << 49, 8461), (squares, 115 << 42, 62000)]:
        upper = start + sum(max(y + w * x for y, x in zip(row, h)) for row in z)
        require(upper < cap * w, "sum of diagonal prices")
    bound = [[], []]
    for reverse in [False, True]:
        # Score the first j+1 length bins in the selected order. A positive
        # lower margin for every mask of m coordinates excludes that event.
        # The multiplier is chosen separately for each mask and threshold.
        arrays = []
        for t in range(DEN + 1):
            margins = (t * a + (DEN - t) * b) * 10**7 - DEN * 2438127603 * (1 << 42)
            penalties = []
            for e in p:
                z = [t * x + (DEN - t) * y for x, y in zip(p[e], q[e])]
                prefix = list(accumulate(reversed(z) if reverse else z, max))
                margins -= 10**7 * prefix[-1]
                penalties.append([(prefix[-1] - v) * 10**7 for v in prefix])
            arrays.append((margins, penalties))
        sizes = [N] * 8
        for mask in range(1, 1 << 8):
            use = [j for j in range(8) if mask >> j & 1]
            k = len(use) - 1
            L, H = -1, sizes[k]
            while L + 1 < H:
                mid = (L + H) // 2
                if any(c + sum(v[j][mid] for j in use) > 0 for c, v in arrays):
                    L = mid
                else:
                    H = mid
            sizes[k] = H
        if reverse:
            bound[1] = [1175 - 5 * n for n in sizes]
        else:
            bound[0] = [925 + 5 * n for n in reversed(sizes)]
    return bound


def combine(groups):
    require(groups, "missing orientation pairs")
    return [
        list(map(fn, zip(*(r[i] for r in groups)))) for i, fn in enumerate([min, max])
    ]


def replay(jobs):
    source = flips.words(REFERENCE)
    maps = flips.words(HERE / "left.txt")
    require(maps and maps.items() <= source.items(), "word disagreement")
    possible, _ = coverage(maps, set())
    data = pairs(source, ROOT / "facets/diagonals.xz")
    active = {s: v for s, v in data.items() if s in possible}
    left, _ = coverage(maps, set(active))
    require(not left, "uncovered state")
    print("Pairs of complementary triangulations", len(active), flush=True)
    with TemporaryDirectory() as work:
        d = Path(work)
        exe = d / "prices"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                str(HERE / "diagonals.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )

        def run(task):
            i, (r, s) = task
            path = d / str(i)
            path.write_bytes(b"2\n" + r + s)
            x, y = subprocess.check_output([exe, path], text=True).splitlines()
            return limits(parse(x, r), parse(y, s))

        with ThreadPoolExecutor(jobs) as pool:
            result = combine(list(pool.map(run, enumerate(active.values()))))
    print("Diagonal lower endpoints in thousandths", result[0])
    print("Diagonal upper endpoints in thousandths", result[1])
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    require(
        sys.byteorder == "little" and 1 <= args.jobs <= 64, "host or number of workers"
    )
    bounds = replay(args.jobs)
    caps = [1110, 1110, 1075, 1075, 1065, 1060, 1055, 1055]
    require(all(v <= c for v, c in zip(bounds[1], caps)), "diagonal bound")
    print("Sum < 8.461. Sum of squared deviations from 1 < .062.")
