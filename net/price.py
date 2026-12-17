"""Directed anchor prices for a common family admitting triangular reconstruction."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, lzma, subprocess, sys
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from refined.geometry import read_cases
from consistency.check import require
from enclosure.codec import LENGTH


def choices(n):
    table = []
    for line in (HERE / f"choices{n}.txt").read_text().splitlines():
        p = tuple(map(int, line.split()))
        require(len(p) == len(set(p)) == 8 and 0 <= min(p) and max(p) < 25, "matching")
        table.append(tuple(zip(p[::2], p[1::2])))
    require(len(table) == len(set(table)) == n, "count")
    return table


def verify(n, jobs):
    require(sys.byteorder == "little" and 1 <= jobs <= 19, "machine")
    words, frame = read_cases(False)
    table = choices(n)
    raw, body = lzma.decompress((HERE / f"prices{n}.xz").read_bytes()).split(b"\n\n", 1)
    y = np.frombuffer(body, dtype=np.uint8).reshape(4, -1)
    a = np.ascontiguousarray(y.T).view("<u4").reshape(19, LENGTH)
    data = ((a >> 1) ^ (np.uint32(0) - (a & 1))).view("<i4")
    lines = raw.splitlines()
    require(len(lines) == 19, "input length")
    rows = []
    for row, line in zip(data, lines):
        i, b, tol = map(int, line.split())
        require(i in words, "map ID")
        p = frame[i]
        require(sorted(p) == list(range(25)), "permutation")
        info = [p.index(x) for rec in table for e in rec for x in e]
        text = " ".join(map(str, [i, words.pop(i), n, b, tol] + info))
        rows.append((i, b, tol, text.encode() + b"\n" + row.tobytes()))
    require(not words, "all words")
    with TemporaryDirectory() as d:
        path = Path(d)
        exe = path / "test"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-march=native",
                "-O3",
                ROOT / "anchors/price.cpp",
                "-o",
                exe,
            ],
            check=True,
        )

        def run(j):
            chunk = rows[j::jobs]
            inputfile = path / str(j)
            inputfile.write_bytes(b"".join(r[3] for r in chunk))
            out = subprocess.check_output([exe, inputfile], text=True).splitlines()
            require(len(out) == len(chunk), "case count")
            scores = []
            for w, r in zip(out, chunk):
                i, m, b, v, tol = map(int, w.split()[:5])
                require((i, b, tol) == r[:3] and m == n and b > 0, "record")
                high = Q(".85") + (Q("243.8127603") - Q(v, 2**42)) * Q(1000, b)
                scores.append(high)
                print(i, n, b, v, tol, float(high), flush=True)
            return scores

        with ThreadPoolExecutor(jobs) as pool:
            top = max(sum(pool.map(run, range(jobs)), []))
    print("highest", n, float(top), flush=True)
    return top


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=3)
    require(verify(8, p.parse_args().jobs) < Q(".976"), "matching coverage")
