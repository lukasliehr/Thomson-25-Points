"""Reproduce the 47-dimensional annulus proof by a cover of four weak planes."""

import argparse
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from arcglobal import entry, series
from arcglobal.nearest import WINDOW, check_gauge, radius
from arcglobal.plane import cover
from arcglobal.verify import build, certify, require


def verify_label(job):
    lib, l, rows = job
    start = time.process_time()
    check_gauge(l)
    items = []
    for i, params in enumerate(rows):
        try:
            values = certify(lib, l, params, False)
        except Exception:
            print("Failure at", l, i, params, flush=True)
            raise
        items.append((params, values))
    counts, _, left = cover(l, items, cap=29)
    require(not left, f"Uncovered at {l}: {left}")
    return l, len(items), dict(counts), round(time.process_time() - start, 2)


def run(jobs):
    table, n = series.table()
    print("Signed sectors", len(table), "Bernstein leaves", n, flush=True)
    records = {k: [] for k in WINDOW}
    for line in (HERE / "stations.txt").read_text().splitlines():
        l, *row = map(int, line.split())
        require(l in records and len(row) == 9)
        records[l].append(row)
    with TemporaryDirectory() as work:
        lib = build(work)
        tasks = [(lib, k, v) for k, v in records.items()]
        with ProcessPoolExecutor(jobs) as pool:
            for k, m, counts, t in pool.map(verify_label, tasks):
                print(
                    "Label",
                    k,
                    "matrices",
                    m,
                    "planar leaves",
                    sum(counts.values()),
                    counts,
                    "CPU seconds",
                    t,
                    flush=True,
                )
    print("Verified radii", [(l, float(radius(l))) for l in WINDOW], flush=True)
    entry.run()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    run(parser.parse_args().jobs)
