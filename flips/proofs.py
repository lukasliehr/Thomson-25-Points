"""Obtain verified forbidden diagonal sets for conditional flat-facet domains."""

from pathlib import Path
import lzma, sys, subprocess, tempfile
from stronger.filter import require

HERE = Path(__file__).resolve().parent


def exclusions(source):
    require(sys.byteorder == "little", "use a little-endian host")
    data = lzma.decompress((HERE / "quads.xz").read_bytes())
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        path = folder / "trees"
        path.write_bytes(data)
        exe = folder / "verify"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                str(HERE / "prove.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        out = subprocess.check_output([exe, source, path], text=True)
    ban = set()
    leaves = 0
    for line in out.splitlines():
        i, v, n, m, *pairs = map(int, line.split())
        es = frozenset(zip(pairs[::2], pairs[1::2]))
        require(
            len(es) == m and len(pairs) == 2 * m and v * 10**7 > 2438127603 * 2**42,
            "weak bound",
        )
        require((i, es) not in ban, "duplicate")
        ban.add((i, es))
        leaves += n
        print(line)
    require(len(ban) == int(data.split(b"\n", 1)[0]), "missing results")
    print("Flat cases excluded", len(ban), "using", leaves, "leaves")
    return ban
