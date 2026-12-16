"""Replay the candidate edge bound and the global alignment bound."""

from pathlib import Path
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import lzma, subprocess, sys, struct
from tempfile import TemporaryDirectory
from io import BytesIO

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "enclosure"))
from codec import decode, LENGTH

sys.path.insert(0, str(ROOT / "contraction"))
from kernel import A, Mat, central, dot, edges, require

U = Fraction(2438127603, 10**7)
SCALE = 2**42


def read_units(path):
    raw = lzma.decompress((HERE / path).read_bytes())
    header, body = raw.split(b"\n\n", 1)
    return header + b"\n", BytesIO(decode(body))


def columns():
    P = Mat(central(0)[0])
    B = P.transpose() * P
    defect = sum(
        x * x
        for x in (
            B - Mat([[int(i == j) * A(25) / 3 for j in range(3)] for i in range(3)])
        ).entries()
    )
    require(defect < A(".04") ** 2, "reference frame")
    H = P * B.inv() * P.transpose()
    return H


def build(source, work):
    exe = Path(work) / "proof"
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-march=native",
            "-pthread",
            str(HERE / source),
            "-o",
            str(exe),
        ],
        check=True,
    )
    return exe


def candidate(jobs):
    header, stream = read_units("candidate.xz")
    P = central(0)[0]
    values = header.splitlines()
    require(len(values) == 69, "target count")
    for e, line in zip(edges, values):
        i, j, h = map(int, line.split())
        require((i, j) == e and abs(dot(P[i], P[j]) - A(h) / 10**8) < A("5.1e-9"), "candidate dot")
    require(stream.readline() == b"1\n" and stream.readline() == b"430\n", "candidate record")
    words = dict(l.split() for l in (ROOT / "graphs" / "fullerenes.txt").read_text().splitlines())
    remain = dict(l.split() for l in (ROOT / "enclosure" / "left.txt").read_text().splitlines())
    require(words["430"] == remain["60"], "same labelling")
    with TemporaryDirectory() as work:
        data = Path(work) / "candidate"
        data.write_bytes(header + stream.read())
        exe = build("replay.cpp", work)
        result = subprocess.check_output([exe, words["430"], data, str(jobs)], text=True)
    rows = [line.split() for line in result.splitlines()]
    require(len(rows) == 206, "leaf count")
    bound = max((U - Fraction(int(v), SCALE)) * 1000 / int(b) for _, b, v, k, count in rows)
    # |t|, |p|, |rounded p| <= 1 on every pair.
    error = 69 * 4 * Fraction(51, 10**10)
    require(bound + error < Fraction(399682, 1000000), "candidate total")
    print(
        f"430: {len(rows)} leaves, {sum(int(r[-1]) for r in rows)} boxes, squared edge-dot error < .399682",
        flush=True,
    )


def validate_frame(row, large):
    # The second block is a 25 by 16 factor for the degree-two Gram matrix.
    # All coefficients are integers scaled by 2^26.
    Y = struct.unpack_from("<400i", row, 4 * 400)
    s = [sum(Y[j::16]) for j in range(16)]
    q = sum(x * x for x in s)
    require(q > 0, "nonzero column sum")
    a = sum(abs(q - 25 * sum(Y[16 * i + j] * s[j] for j in range(16))) for i in range(25))
    require(Fraction(a, q) <= Fraction(13 if large else 23, 100), "frame approximation")
    require(Fraction(625 * 2**52, q) <= Fraction(162 if large else 164, 100) ** 2, "frame weights")


def polar_bound(C, a, u, b):
    # C,a,u,b in thousandths. Each step covers a full interval of z^2.
    for j in range(1, C + 1):
        z = A(j) / 1000
        residual = (A(2 * b * (C - j + 1)) / 10**6).sqrt()
        m = A(".817") * (A(a) / 1000 + A(u) / 1000 * residual)
        v = A(25) / 3 - m - z
        require(v > 0, "polar decomposition invertible")
        bound = (
            z
            + ((m + A(".04") + A(".817") * z) ** 2 + z**2 / 3) / (v.sqrt() + A("8.29").sqrt()) ** 2
        )
        require(bound < 25 * A(".275") ** 2, "aligned point error")


def alignment(jobs):
    header, stream = read_units("alignment.xz")
    H = columns()
    ints = list(map(int, header.split()))
    require(len(ints) == 625, "projection-size")
    for i in range(25):
        for j in range(25):
            require(abs(H[i, j] - A(ints[25 * i + j]) / 10**9) < A("5.1e-10"), "projection entries")
    words = dict(l.split() for l in (ROOT / "enclosure" / "left.txt").read_text().splitlines())
    require(int(stream.readline()) == len(words) == 69, "map count")
    records = {}
    weights = {}
    for _ in range(69):
        i, p = stream.readline().decode().split()
        word = words[i]
        require(
            i not in records and "".join(sorted(p)) == "abcdefghijklmnopqrstuvwxy", "permutation"
        )
        typ, b, k = stream.readline().decode().split()
        require(typ == "L", "record type")
        raw = stream.read(4 * LENGTH)
        require(len(raw) == 4 * LENGTH, "record length")
        weights[i] = (raw, int(b))
        records[i] = f"{i} {word} {p} {b} {k}\n".encode() + raw
    require(not stream.read() and records.keys() == words.keys(), "map coverage")
    with TemporaryDirectory() as work:
        exe = build("projectproof.cpp", work)

        def run(chunk):
            part, keys = chunk
            data = Path(work) / str(part)
            data.write_bytes(header + b"".join(records[i] for i in keys))
            out = subprocess.check_output([exe, data], text=True)
            rows = [line.split() for line in out.splitlines()]
            require([r[0] for r in rows] == keys, "replayed records")
            return [
                (i, (U - Fraction(int(v), SCALE)) * 1000 / int(b)) for i, b, v, k, _, count in rows
            ]

        chunks = [(j, list(records)[j::jobs]) for j in range(jobs)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            bounds = sum(pool.map(run, chunks), [])
    for i, rawbound in bounds:
        upper = rawbound + 600 * Fraction(51, 10**11)
        require(upper < Fraction(1765, 1000), "projection comparison")
        large = upper >= Fraction(1750, 1000)
        factors, b = weights[i]
        require(b <= (87 if large else 100), "penalty scale")
        validate_frame(factors, large)
    polar_bound(1750, 230, 1640, 100)
    polar_bound(1765, 130, 1620, 87)
    print("All 69 maps: squared normal component < 1.765, aligned RMS chord < .275", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--only", choices=("candidate", "alignment"))
    args = parser.parse_args()
    require(sys.byteorder == "little" and 1 <= args.jobs <= 32, "host and threads")
    if args.only != "alignment":
        candidate(args.jobs)
    if args.only != "candidate":
        alignment(args.jobs)
