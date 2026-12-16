"""Directed counts on every word of the 25-map checkpoint."""

import argparse
import hashlib
import io
import lzma
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIGEST = "c7be0e0afb8e152de97b73abfdac7a117ec80c10992aff1dde2d956dbde6a930"
TARGET = {760: 19, 770: 24, 780: 29, 1800: 30, 1850: 20}
LENGTH = 4 * (13 * 25 * 16 + 25 + 69 * 29)


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def records():
    data = (HERE.parent / "remaining/left.txt").read_bytes()
    require(hashlib.sha256(data).hexdigest() == DIGEST, "25-map input")
    words = {int(i): s for i, s in map(bytes.split, data.splitlines())}
    require(len(words) == 25, "word count")
    stream = io.BytesIO(lzma.decompress((HERE / "counts.xz").read_bytes()))
    result = {}
    while header := stream.readline():
        a, s, b, c, d = header.split()
        i, t, beta, tol = map(int, (a, b, c, d))
        require(
            s == words[i] and t in TARGET and (i, t) not in result, "table assignment"
        )
        require(0 < beta <= 100 and 0 < tol <= 500, "parameters")
        block = stream.read(LENGTH)
        require(len(block) == LENGTH, "witness data")
        result[i, t] = (beta, tol, header + block)
    require(
        set(result) == {(i, t) for i in words for t in TARGET}, "incomplete coverage"
    )
    return result


def verify(jobs):
    require(
        sys.byteorder == "little" and 1 <= jobs <= 16,
        "little-endian host and thread count",
    )
    payload = records()
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "count"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                str(HERE / "count.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )

        def run(keys):
            blob = b"".join(payload[k][-1] for k in keys)
            result = subprocess.check_output([exe], input=blob)
            rows = [tuple(map(int, r.split())) for r in result.splitlines()]
            require([(i, t) for i, t, b, e, r, v, u in rows] == keys, "row order")
            return rows

        keys = sorted(payload)
        with ThreadPoolExecutor(jobs) as pool:
            rows = sum(pool.map(run, [keys[j::jobs] for j in range(jobs)]), [])
    margins = {k: [] for k in TARGET}
    for i, t, b, e, r, v, u in rows:
        require(payload[i, t][:2] == (b, e), "witness parameters")
        margin = r * 10**7 - (2438127603 + (TARGET[t] - 1) * b * 10000) * (1 << 42)
        require(margin > 0, ("failed row", i, t))
        margins[t].append((margin, i))
    for k in TARGET:
        margin, i = min(margins[k])
        print(
            k,
            "in thousandths, count at least",
            TARGET[k],
            "least margin numerator",
            margin,
            "on",
            i,
        )
    print(
        "Triangle boxes",
        sum(r[-2] for r in rows),
        "nonedge intervals",
        sum(r[-1] for r in rows),
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=1)
    verify(ap.parse_args().jobs)
