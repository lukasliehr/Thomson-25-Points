"""Verify the other 35 maps using the same simultaneous orthogonal alignment."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from focus.check import A, ROOT, LENGTH, SCALE, U, build, columns, read_units, require
from focus.rows import joint_spread, alignment_labels


def leaves(stream, group, emit, box, depth=0):
    require(depth <= 40, "row tree depth")
    fields = stream.readline().decode().split()
    require(len(fields) == 3, "row tree format")
    typ, h, k = fields
    if typ == "S":
        e, t = int(h), int(k)
        require(0 <= e < 69, "edge index")
        lo, hi = box[e]
        require(lo < t < hi, "noninterior split")
        for interval in [(lo, t), (t, hi)]:
            box[e] = interval
            leaves(stream, group, emit, box, depth + 1)
        box[e] = (lo, hi)
    else:
        require(typ == "L" and 0 < int(h) <= 2000 and 1 <= int(k) <= 2000, "row leaf")
        raw = stream.read(4 * LENGTH)
        require(len(raw) == 4 * LENGTH, "short input")
        endpoints = " ".join(f"{x} {y}" for x, y in box)
        emit(f"{group} {int(h)} {int(k)} {endpoints}\n".encode() + raw)


def optimal_rotation():
    # Correct the whitened polar alignment to the nearest orthogonal copy of P.
    q = A(25) / 3
    h = (q + A(".348")).sqrt()
    l = (q - A(".348") - A("1.765")).sqrt()
    err = A(".007")
    require(err * (q.sqrt() + A("8.29").sqrt()) > A(".04"), "square root perturbation")
    alpha = q.sqrt() * l - err * h
    require(alpha > 7 and err * (h - l) / alpha < A(".0005"), "rotation correction")
    r = A(".58")
    require(A(".579") + A(".0005") < r, "chord bound")
    require(r * r * (1 - r * r / 4) < A(".556") ** 2, "tangent radius")


def verify(jobs):
    labels = alignment_labels()
    data = {
        i: w
        for i, w in map(
            str.split, (ROOT / "rigorous/left.txt").read_text().splitlines()
        )
    }
    original = dict(
        l.split() for l in (ROOT / "enclosure/left.txt").read_text().splitlines()
    )
    require(
        len(data) == 37
        and data.items() <= original.items()
        and {"59", "60"} <= data.keys(),
        "words",
    )
    required = {(i, 1 << j) for i in data if i not in {"59", "60"} for j in range(25)}
    header, stream = read_units("individual.xz")
    H = columns()
    entries = list(map(int, header.split()))
    require(len(entries) == 625 and 2300 * 10**11 > 51 * SCALE, "enclosure scale")
    for i in range(25):
        for j in range(25):
            require(
                abs(H[i, j] - A(entries[25 * i + j]) / 10**9) < A("5.1e-10"),
                "projection entry",
            )
    records = []
    n = int(stream.readline())
    require(n == len(required) == 875, "row count")
    for _ in range(n):
        i, p, m = stream.readline().decode().split()
        key = i, int(m)
        require(key in required and p == labels[i], "alignment or duplicate row")
        required.remove(key)
        group = f"{i} {data[i]} {p} {int(m)}"
        leaves(stream, group, records.append, [(580, 1175)] * 69)
    require(not required and not stream.read(), "row coverage")
    print("Covered rows", n, "terminal domains", len(records), flush=True)
    with TemporaryDirectory() as work:
        exe = build("rowproof.cpp", work)

        def run(j):
            path = Path(work) / str(j)
            chunk = records[j::jobs]
            path.write_bytes(header + b"".join(chunk))
            out = subprocess.check_output([exe, path, "--restricted"], text=True)
            rows = [l.split() for l in out.splitlines()]
            require(len(rows) == len(chunk), "omitted leaf")
            bounds = []
            for (i, m, b, v, k, _, count), r in zip(rows, chunk):
                fields = r.split(b"\n", 1)[0].decode().split()
                require(
                    [i, m, b, k] == [fields[t] for t in (0, 3, 4, 5)], "leaf mismatch"
                )
                bounds.append((U - Fraction(int(v), SCALE)) * 1000 / int(b))
            peak = max(bounds)
            if peak >= Fraction(307, 1000):
                print("Largest exception", rows[bounds.index(peak)][:6], flush=True)
            return peak

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            upper = max(pool.map(run, range(jobs)))
    print("Maximum row price bound", upper, flush=True)
    require(upper < Fraction(307, 1000), "insufficient row bound")
    joint_spread(".307", ".579")
    optimal_rotation()
    print(
        "Together with focus/rows.py, maximum displacement < .579 and < .58 in the optimal gauge."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    require(sys.byteorder == "little" and 1 <= args.jobs <= 32, "host and threads")
    verify(args.jobs)
