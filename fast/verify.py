"""Generate interval tables and independently replay graph exclusions."""

import argparse
import csv
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from records import HERE, load_words, read, records, require


def compile_cpp(source, target, wide, mode=()):
    flags = ["-std=c++17", "-O3", "-march=native"]
    if wide:
        flags.append("-DWIDE")
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            *flags,
            *mode,
            str(HERE / source),
            "-o",
            str(target),
        ],
        check=True,
    )


def tables(temp, wide):
    subprocess.run(
        [sys.executable, "-B", str(HERE / "tables.py")] + (["--wide"] if wide else []),
        cwd=temp,
        check=True,
    )
    return temp / ("wide.bin" if wide else "table.bin")


def verify(bundle, words, wide, temp, expected=None):
    if sys.byteorder != "little":
        raise RuntimeError("The fixed-point checker expects a little-endian host")
    blob = read(bundle)
    ids = []
    for i, w, _ in records(blob, wide):
        require(words.get(i) == w)
        ids.append(i)
    require(ids and (expected is None or set(ids) == set(expected)))
    print(f"Verifying {len(ids)} graph embeddings", flush=True)
    path = temp / "witnesses.bin"
    path.write_bytes(blob)
    prices = tables(temp, wide)
    exe = temp / "check"
    compile_cpp("check.cpp", exe, wide)
    result = subprocess.run(
        [exe, prices, path], check=True, capture_output=True, text=True
    )
    print(result.stderr, end="")
    rows = [line.split() for line in result.stdout.splitlines()]
    require([int(i) for i, _, _, _ in rows] == ids)
    for i, b, success, _ in rows:
        require(success == "1" and (expected is None or expected[int(i)] == int(b)))
    print(
        f"Lowest verified energy bound {min(int(r[1]) for r in rows)}/{2 ** (47 if wide else 41)}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path)
    parser.add_argument(
        "--words",
        type=Path,
        help="Input file. First column is an ID, second is the cyclic word.",
    )
    parser.add_argument(
        "--coarse",
        action="store_true",
        help="Use degree 7 instead of degree 13 for a supplied bundle",
    )
    args = parser.parse_args()
    expected = None
    if args.bundle is None:
        require(not args.coarse and args.words is None)
        args.bundle = HERE / "fullerenes.xz"
        args.words = HERE.parent / "graphs/fullerenes.txt"
        with open(HERE / "margins.csv") as stream:
            expected = {
                int(r["index"]): int(r["lower_bound_numerator"])
                for r in csv.DictReader(stream)
                if r["excluded"] == "1"
            }
        require(len(expected) == 75)
    require(args.words is not None)
    with tempfile.TemporaryDirectory() as temp:
        verify(
            args.bundle, load_words(args.words), not args.coarse, Path(temp), expected
        )


if __name__ == "__main__":
    main()
