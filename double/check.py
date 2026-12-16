"""Price ordered pairs of disjoint edges on each of the 25 possible triangulations."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, io, lzma, subprocess, sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from enclosure.codec import LENGTH, decode
from consistency.check import require


def verify(jobs):
    require(sys.byteorder == "little" and 1 <= jobs <= 25, "host or thread count")
    words = dict(
        s.split() for s in (ROOT / "remaining/left.txt").read_text().splitlines()
    )
    stream = io.BytesIO(decode(lzma.decompress((HERE / "pairs.xz").read_bytes())))
    n = int(stream.readline())
    require(n == len(words) == 25, "coverage")
    rows = []
    for _ in range(n):
        info = stream.readline().decode().split()
        i, m = info[:2]
        require(i in words and len(info) == 2 + 4 * int(m), "assignment")
        typ, b, tol = stream.readline().decode().split()
        require(typ == "L", "record type")
        raw = stream.read(4 * LENGTH)
        require(len(raw) == 4 * LENGTH, "truncated matrix")
        line = " ".join([i, words.pop(i), m, b, tol] + info[2:])
        rows.append((i, m, b, tol, line.encode() + b"\n" + raw))
    require(not words and not stream.read(), "unexpected data")
    with TemporaryDirectory() as d:
        path = Path(d)
        exe = path / "test"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-march=native",
                "-O3",
                HERE / "price.cpp",
                "-o",
                exe,
            ],
            check=True,
        )

        def run(j):
            chunk = rows[j::jobs]
            inputfile = path / str(j)
            inputfile.write_bytes(b"".join(r[4] for r in chunk))
            out = subprocess.check_output([exe, inputfile], text=True)
            data = [x.split() for x in out.splitlines()]
            require(len(data) == len(chunk), "unverified input")
            for (i, m, b, v, tol, _, _), r in zip(data, chunk):
                require((i, m, b, tol) == r[:4], "case mismatch")
            return data

        with ThreadPoolExecutor(jobs) as pool:
            result = sum(pool.map(run, range(jobs)), [])
    for r in sorted(result, key=lambda r: int(r[0])):
        print(*r)
    least = min(int(r[3]) for r in result)
    require(least * 10**7 > 2438127603 * 2**42, "inadequate pair price")
    print(
        "All 25 triangulations passed. Least raised price numerator",
        least,
        "at scale 2^42.",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    verify(parser.parse_args().jobs)
