"""Audit the optional layers on published inputs and a mixed test case."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import lzma
import subprocess
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from lens.check import require, words
from bridge.geometry.verify_box import input_data as geometry
from bridge.angfast.packet import input_data as joint


def slab(label, limit, tolerance, bends=False):
    data = lzma.decompress((ROOT / f"bridge/stress/slab{label}_{limit}.xz").read_bytes())
    raw = np.frombuffer(data, dtype="<i4", count=9826)
    angles = list(map(int, data[9826 * 4:].split()))
    n = angles.pop(0)
    rows = np.array(angles).reshape(n, 1 + 25 + 69 + 46)
    stem = [words()[label], tolerance] + [limit, 1175] + [580, 1175] * 68
    stem.extend([0] * (1 + 69 * 21 + 301))
    suffix = [n] + [4 * 2**42 // 5 if bends else 0] * 69
    for row in rows:
        kink = row[26:95] // 2 if bends else [0] * 69
        suffix.extend([*row[:95], *kink, *row[95:]])
    return stem + raw.tolist(), suffix


def fixtures():
    for label, limit, eps, old in [(59, 885, 58, 1072302486000096), (60, 880, 50, 1072304399929327)]:
        base, angles = slab(label, limit, eps)
        yield f"angular {label}", " ".join(map(str, base + angles)), old
    source = ROOT / "bridge/geometry/candidate.xz"
    base = geometry(json.loads(lzma.decompress(source.read_bytes())))
    yield "diagonal 60", base + " 0" * 70, 1072300358316081
    _, angles = slab(60, 880, 50, bends=True)
    yield "mixed with bends", base + " " + " ".join(map(str, angles)), None


def run(args, work):
    flags = ["g++", "-std=c++20", "-O3", "-march=native", "-ffp-contract=off", "-fno-math-errno"]
    for exe, extra in [("combined", []), ("audit", ["-DSPEED_AUDIT"])]:
        subprocess.run([*flags, *extra, HERE/"combined.cpp", "-o", work/exe], check=True)
    if args.reference:
        subprocess.run([*flags, ROOT/"bridge/angfast/verify.cpp", "-o", work/"reference"], check=True)

    inputs = list(fixtures())
    for path in args.packet:
        record = joint(json.loads(lzma.decompress(path.read_bytes()))).strip()
        inputs.append((path.name, record, None))
    batch = "\n".join(record for _,record,_ in inputs) + "\n"
    plain = subprocess.check_output([work/"combined"], input=batch, text=True)
    audit = subprocess.run([work/"audit"], input=batch, text=True, capture_output=True, check=True)
    require(audit.stdout == plain, "audit changed verdict")
    for (name, record, old), line, log in zip(inputs, plain.splitlines(), audit.stderr.splitlines(), strict=True):
        low, _, _, charge = map(int, line.split())
        low2, hi, tol = map(int, log.split())
        require(low == low2 and low <= hi, "sample violation")
        if old is not None:
            require(low >= old, "regression on published witness")
        if args.reference:
            out = subprocess.check_output([work/"reference"], input=record, text=True)
            prev, _, _, other = map(int, out.split())
            require(charge == other and prev <= hi, "reference mismatch")
            old = prev
        print(name, "lower", low, "sample upper", hi, "tolerance", tol, "reference", old, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference", action="store_true", help="also run the slower integer checker on each input")
    p.add_argument("packet", nargs="*", type=Path, help="additional compressed angfast packet")
    args = p.parse_args()
    require(sys.byteorder == "little", "byte order")
    with TemporaryDirectory() as work:
        run(args, Path(work))
