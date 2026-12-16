"""Replay the adaptive interval trees for a subset of the harder triangulations."""

import argparse, lzma, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
from partition import parts, split

HERE = Path(__file__).resolve().parent


def check(tree, words, slabs=False, jobs=1):
    if sys.byteorder != "little":
        raise RuntimeError("use a little-endian host")
    with TemporaryDirectory() as work:
        raw = lzma.decompress(Path(tree).read_bytes())
        exe = Path(work) / "check"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                str(HERE / ("slabs.cpp" if slabs else "replay.cpp")),
                "-o",
                exe,
            ],
            check=True,
        )

        def verify(task):
            k, (expected, blob) = task
            path = Path(work) / f"tree{k}"
            path.write_bytes(blob)
            cmd = [exe, str(words), str(path)]
            out = subprocess.check_output(cmd, text=True)
            ids = set()
            for line in out.splitlines():
                if slabs:
                    ids.add(int(line.split()[0]))
                elif line.startswith("certified "):
                    if int(line.split()[1]) != len(ids):
                        raise ArithmeticError("wrong graph tally")
                else:
                    idx, nleaf, bound, *_ = line.split()
                    if int(bound) * 10**7 <= 2438127603 * 2**42:
                        raise ArithmeticError("too small")
                    ids.add(int(idx))
            if not ids or (expected is not None and ids != expected):
                raise ArithmeticError("wrong tree set")
            return ids, out

        if slabs or jobs == 1:
            tasks = [(None, raw)]
        else:
            tasks = list(split(parts(raw), jobs))
        covered = set()
        with ThreadPoolExecutor(len(tasks)) as pool:
            for ids, out in pool.map(verify, enumerate(tasks)):
                if ids & covered:
                    raise ArithmeticError("duplicate tree")
                covered.update(ids)
                print(out, end="", flush=True)
        return covered


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tree", type=Path, default=HERE / "trees.xz")
    ap.add_argument("--words", type=Path, default=HERE.parent / "graphs/fullerenes.txt")
    ap.add_argument("--slabs", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    a = ap.parse_args()
    check(HERE / "slabs.xz" if a.slabs else a.tree, a.words, a.slabs, a.jobs)
