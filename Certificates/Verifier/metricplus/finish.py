"""Take the proved 4,063 rows through the smaller 1,038-map replay."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import hashlib
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "fast"))
from records import pack, require
from verify import tables, compile_cpp
from cells.partition import parts

DIGEST = "5b18a8fbc5df36adcf2383dea47818ea187829a7d484e68df23bfb56591598da"
LIMIT = 2438127603


def matrices():
    # The numerical proof checks the decoded integers directly.
    n = 2888
    raw = lzma.decompress((HERE / "matrices.xz").read_bytes())
    require(len(raw) == n * (2 + 209 + 5570 * 4))
    ids = list(map(int, np.frombuffer(raw, "<u2", n)))
    require(len(set(ids)) == n)
    powers = np.frombuffer(raw, "u1", n * 209, 2 * n).reshape(n, 209)
    require(powers.max() <= 22)
    planes = np.frombuffer(raw, "u1", offset=n * 211).reshape(4, -1)
    z = np.ascontiguousarray(planes.T).view("<u4").reshape(5570, n)
    a = ((z >> 1) ^ (np.uint32(0) - (z & 1))).T.copy()
    cols = a[:, :5200].reshape(n, 208, 25)
    cols <<= powers[:, :208, None]
    a[:, :5200] = cols.reshape(n, 13, 16, 25).transpose(0, 1, 3, 2).reshape(n, -1)
    a[:, 5200:] <<= powers[:, 208:]
    return {i: row.tobytes() for i, row in zip(ids, a.astype("<u4"), strict=True)}


def grid(records, words, jobs, work):
    ids = sorted(records)
    require(set(ids) <= words.keys())
    table = tables(work, True)
    exe = work / "wide"
    compile_cpp("check.cpp", exe, True)

    def verify(part):
        group = ids[part::jobs]
        src = work / f"part{part}"
        src.write_bytes(b"".join(pack(i, words[i], records[i], True) for i in group))
        result = subprocess.check_output([exe, table, src], text=True)
        lines = [line.split() for line in result.splitlines()]
        require([int(i) for i, b, ok, _ in lines] == group)
        require(
            all(
                ok == "1" and int(b) * 10**7 > LIMIT * (1 << 47)
                for i, b, ok, _ in lines
            )
        )
        return min(int(b) for _, b, _, _ in lines)

    with ThreadPoolExecutor(jobs) as pool:
        low = min(pool.map(verify, range(jobs)))
    print("Wide grid", len(ids), "graphs, minimum", f"{low}/2^47", flush=True)


def adaptive(file, expected, words, jobs, work):
    require(set(expected) <= words.keys())
    path = work / "adaptive.txt"
    path.write_text("".join(f"{i} {words[i]}\n" for i in sorted(expected)))
    result = subprocess.check_output(
        [
            sys.executable,
            "-B",
            ROOT / "cells/check.py",
            "--tree",
            file,
            "--words",
            path,
            "--jobs",
            str(jobs),
        ],
        text=True,
    )
    lines = [r.split() for r in result.splitlines() if r and r[0].isdigit()]
    require(len(lines) == 186 and {int(r[0]) for r in lines} == set(expected))
    low = min(int(r[2]) for r in lines)
    require(low * 10**7 > LIMIT * (1 << 42))
    print(
        "Adaptive",
        len(expected),
        "graphs,",
        len(lines),
        "leaves, minimum",
        f"{low}/2^42",
    )


def check(filtered, jobs):
    require(1 <= jobs <= 64 and sys.byteorder == "little")
    inputs = [(filtered / f"{branch}.txt").read_text() for branch in ("high", "mixed")]
    require(hashlib.sha256("".join(inputs).encode()).hexdigest() == DIGEST)
    require([len(s.splitlines()) for s in inputs] == [774, 3289])
    lines = "".join(inputs).splitlines(keepends=True)
    words = {i: row.split()[1] for i, row in enumerate(lines)}
    direct = matrices()
    file = HERE / "trees.xz"
    trees = parts(lzma.decompress(file.read_bytes()))
    require(len(trees) == 137 and not direct.keys() & trees.keys())
    with tempfile.TemporaryDirectory() as where:
        work = Path(where)
        grid(direct, words, jobs, work)
        adaptive(file, trees, words, jobs, work)
    keep = words.keys() - direct.keys() - trees.keys()
    for branch, a, b, n in [("high", 0, 774, 206), ("mixed", 774, 4063, 832)]:
        left = [lines[i] for i in range(a, b) if i in keep]
        require(
            len(left) == n
            and "".join(left) == (ROOT / f"run/{branch}_left.txt").read_text()
        )
    print("Reproduced all 1038 rows in order. Global optimality remains open.")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument(
        "filtered", type=Path, help="directory written by metricplus/check.py"
    )
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    check(args.filtered, args.jobs)
