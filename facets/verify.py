"""Interval and flip replay for the order statistics of four flat facets."""

from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
import argparse
import io
import lzma
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "flips"))
import check as flips
from maps import read, write, flip, all_edges, parse, require

BYTES = 4 * (13 * 25 * 16 + 25 + 69 * 29)
REFERENCE = ROOT / "enclosure/left.txt"


def record(stream):
    header = stream.readline()
    fields = header.decode("ascii").split()
    require(len(fields) == 7, "malformed header")
    ident, tol = map(int, fields[:2])
    word = fields[2]
    faces = parse(word)
    edges = sorted((u, v) for u, v, _, _ in all_edges(read(word)))
    indices = list(map(int, fields[3:]))
    require(len(edges) == 69 and all(0 <= j < 69 for j in indices), "edge index")
    S = frozenset(edges[j] for j in indices)
    require(len(S) == 4, "duplicate diagonal")
    for f, _ in faces:
        incident = sum(tuple(sorted(e)) in S for e in combinations(f, 2))
        require(incident <= 1, "two diagonals share a triangle")
    w = stream.read(BYTES)
    require(len(w) == BYTES, "truncated matrix")
    return ident, word, S, header + w


def changed(word, S):
    graph = read(word)
    other = set()
    for a, b in sorted(S):
        e = next(v for v in all_edges(graph) if v[:2] == (a, b))
        graph = flip(graph, e)
        other.add(tuple(sorted(e[2:])))
    return write(graph), frozenset(other)


def pairs(source, path):
    raw = lzma.decompress(Path(path).read_bytes())
    stream = io.BytesIO(raw)
    n = int(stream.readline())
    require(n >= 0 and n % 2 == 0, "unpaired records")
    table = {}
    for _ in range(n // 2):
        i, w, S, r = record(stream)
        j, v, T, s = record(stream)
        require(i == j and source[i] == w, "wrong source map")
        require(changed(w, S) == (v, T), "not the complementary triangulation")
        require((i, S) not in table, "duplicate source")
        table[i, S] = (r, s)
    require(not stream.read(), "trailing bytes")
    return table


def coverage(words, ban):
    """Use exactly the maps in words. The prior check supplies the assumptions."""
    transitions = flips.index(words)
    faces = {
        i: [{tuple(sorted(k)) for k in combinations(f, 2)} for f, _ in parse(w)]
        for i, w in words.items()
    }
    possible = set()

    def report(T, states, n):
        if n == 4:
            possible.update(states)

    counts = flips.superset(words, transitions, faces, ban, report)
    return possible, counts


def check_bounds(table, jobs):
    require(sys.byteorder == "little", "use a little-endian host")
    if not table:
        print("No four-facet state needs a matrix bound")
        return
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        exe = folder / "prices"
        subprocess.run(
            [
                "g++",
                "-O3",
                "-march=native",
                "-std=c++20",
                str(HERE / "certify.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        records = [item for pair in table.values() for item in pair]

        def run(k):
            block = records[k::jobs]
            if not block:
                return []
            path = folder / str(k)
            path.write_bytes(str(len(block)).encode() + b"\n" + b"".join(block))
            lines = subprocess.check_output([exe, path], text=True).splitlines()
            require(len(lines) == len(block), "missing result")
            scores = []
            for row, raw in zip(lines, block):
                fields = list(map(int, row.split()))
                require(
                    len(fields) == 6
                    and fields[:2]
                    == list(map(int, raw.split(b"\n", 1)[0].split()[:2])),
                    "wrong result",
                )
                require(
                    all(s * 10**7 > 2438127603 * 2**42 for s in fields[2:]),
                    "insufficient margin",
                )
                scores.append(fields[2:])
            return scores

        with ThreadPoolExecutor(jobs) as pool:
            scores = [s for out in pool.map(run, range(jobs)) for s in out]
        print("Certified orientations", len(scores))
        print(
            "Minimum numerators in units of 2^-42", *(min(col) for col in zip(*scores))
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--maps",
        type=Path,
        default=REFERENCE,
        help="previously established subset of the 69 words",
    )
    parser.add_argument(
        "--payload",
        type=Path,
        default=HERE / "diagonals.xz",
        help="compressed orientation records",
    )
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    require(1 <= args.jobs <= 64, "invalid worker count")
    original = flips.words(REFERENCE)
    maps = flips.words(args.maps)
    require(
        bool(maps) and maps.items() <= original.items(), "not a subset of the reference"
    )
    data = pairs(original, args.payload)
    possible, _ = coverage(maps, set())
    active = {s: v for s, v in data.items() if s in possible}
    print(
        "Admissible four-flat states",
        len(possible),
        "active pairs of witnesses",
        len(active),
        flush=True,
    )
    check_bounds(active, args.jobs)
    left, _ = coverage(maps, set(active))
    require(not left, "an unexcluded violating state remains")
    print("The eight diagonals in any four-quadrilateral hull satisfy all four bounds.")


if __name__ == "__main__":
    main()
