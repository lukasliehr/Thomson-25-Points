"""Check an equilibrium-based restriction on mixed graph 13002487."""

import argparse
import lzma
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
INDEX = 13002487


def require(ok):
    if not ok:
        raise ArithmeticError("stationarity certificate rejected")


def check(path):
    raw = lzma.decompress(path.read_bytes())
    header = raw.split(b"\n", 1)[0].decode("ascii").split()
    graph = (HERE.parent / "run" / "mixed_left.txt").read_text().splitlines()
    (word,) = [w for i, w in (line.split() for line in graph) if int(i) == INDEX]
    require(header == [str(INDEX), word, "33", "685", "24"])

    # Check that the second edge follows by a relabelling of the same map.
    link = [[ord(x) - 97 for x in s] for s in word.split(",")]
    edges = sorted((i, j) for i in range(25) for j in link[i] if i < j)
    require(edges[33] == (8, 18) and edges[55] == (16, 24))
    p = [21, 20, 22, 14, 13, 12, 11, 19, 24, 23, 15, 6, 5, 4, 3, 10, 18, 17, 16, 7, 1, 0, 2, 9, 8]
    require(sorted(p) == list(range(25)) and {p[8], p[18]} == {16, 24})

    def matches(i, direction):
        a = [p[j] for j in link[i]]
        b = link[p[i]][::direction]
        return any(a == b[j:] + b[:j] for j in range(len(b)))

    require(any(all(matches(i, d) for i in range(25)) for d in (1, -1)))
    with TemporaryDirectory() as work:
        source = HERE / "proof.cpp"
        exe = Path(work) / "proof"
        data = Path(work) / "payload"
        data.write_bytes(raw)
        subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", source, "-o", exe], check=True)
        subprocess.run([exe, data], check=True)
    print("Mixed 13002487 requires r(8,18) > .685 and r(16,24) > .685")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=HERE / "force.xz")
    check(parser.parse_args().certificate)
