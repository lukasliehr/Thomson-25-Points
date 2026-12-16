"""Global constraint on the 69 simultaneous Gram errors of graph 430."""

import lzma
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "contraction"))
from kernel import A, central, dot, edges, require


def main():
    require(sys.byteorder == "little")
    raw = lzma.decompress((HERE / "aggregate.xz").read_bytes())
    centers = raw.split(b"\n", 70)
    require(len(centers) == 71 and centers[0] == b"300 22")
    P = central(0)[0]
    for (i, j), r in zip(edges, centers[1:70]):
        u, v, t = map(int, r.split())
        require((u, v) == (i, j))
        require(abs(dot(P[i], P[j]) - A(t) / 100000000) < A("0.0000000051"))
    with tempfile.TemporaryDirectory() as root:
        dest = Path(root)
        file = dest / "data"
        file.write_bytes(raw)
        exe = dest / "trial"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                str(HERE / "aggregate.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        line = subprocess.check_output(
            [exe, HERE.parent / "graphs/fullerenes.txt", file], text=True
        )
        num, b, _ = line.split()
        require(int(num) == 300)
        # Allow 0.0001 for replacing rounded inner products by the certified ones.
        require(int(b) * 10**7 > (2438127603 - 300 * 5179) * 2**42)
        print(line.strip())
        print("Graph 430, sum of 69 squared inner product errors < 0.518.")


if __name__ == "__main__":
    main()
