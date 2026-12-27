"""Pack candidate witnesses. The numerical checker is required separately."""

from pathlib import Path
import sys, lzma
from check import words, INTS, product, require, parse
import numpy as np


def candidate(path, idx, tol):
    v = np.fromfile(path, dtype="<f8")
    require(
        len(v) == INTS
        and np.isfinite(v).all()
        and abs(v).max() <= 2
        and 0 < tol <= 1000,
        "bad numerical fit",
    )
    return f"{idx} {tol}\n".encode() + np.rint(v * 2**26).astype("<i4").tobytes()


def bundle(path, rows):
    data = words()
    require(rows.keys() <= data.keys(), "unknown input")
    blob = product(data, rows)
    require(parse(blob[32:]) == rows, "bad assembly")
    path.write_bytes(lzma.compress(blob, preset=6))


if __name__ == "__main__":
    dst, src, listing = map(Path, sys.argv[1:4])
    rows = {}
    for line in listing.read_text().splitlines():
        idx, tol = map(int, line.split())
        rows[idx] = candidate(src / str(idx), idx, tol)
    bundle(dst, rows)
