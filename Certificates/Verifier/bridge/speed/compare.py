"""Cross-check pure projection certificates on an AVX-512 verification host."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import lzma
import random
import resource
import subprocess
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from bridge.map66.check import revised
from lens import union
from lens.check import require


def vectors(work, size):
    revised(work / "local66.xz")
    cases, _ = union.load(work / "local66.xz", {66})
    path = ROOT / "bridge/map66/bounds.xz"
    data = np.frombuffer(lzma.decompress(path.read_bytes()), dtype="<i8")
    ledger = dict(zip(sorted(cases), map(int, data), strict=True))
    rng = random.Random(822336)
    keys = rng.sample(sorted(cases), len(cases))
    if size:
        keys = keys[:size]
    yield "map66", [(k, cases[k], ledger[k]) for k in keys]
    del cases, ledger
    data = np.frombuffer(lzma.decompress((ROOT / "lens/bounds.xz").read_bytes()), dtype="<i8")
    for filename, ids, count in [
        ("union.xz", set(union.words()) - {59, 60, 73}, 761),
        ("hard.xz", {73}, 5035),
        ("tighter.xz", {59, 60}, 1537),
    ]:
        cases, _ = union.load(ROOT / "lens" / filename, ids)
        ledger = dict(zip(sorted(cases), map(int, data[:count]), strict=True))
        data = data[count:]
        keys = rng.sample(sorted(cases), min(size or 64, len(cases)))
        yield filename, [(k, cases[k], ledger[k]) for k in keys]
        del cases, ledger
    require(not len(data), "ledger consumed")


def timed(exe, path):
    def cpu():
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        return usage.ru_utime + usage.ru_stime
    before = cpu()
    result = subprocess.check_output([exe, path])
    return result, cpu() - before


def test(work, name, rows, baseline):
    path = work / "batch"
    path.write_bytes(b"".join(v[-1] for _, v, _ in rows))
    plain, seconds = timed(work / "price", path)
    if baseline:
        original, previous = timed(work / "original", path)
        for (key, _, m), line in zip(rows, original.splitlines(), strict=True):
            fields = line.split()
            require(fields[0].decode() == key and int(fields[3]) == m, "original ledger mismatch")
        print("Original CPU seconds", previous, "fast CPU seconds", seconds, "speedup", previous/seconds, flush=True)
    audit = subprocess.run([work / "audit", path], capture_output=True, check=True)
    require(audit.stdout == plain, "audit changed verdict")
    improvements = []
    overhead = []
    elapsed = 0.0
    for (key, case, m), line, log in zip(rows, plain.splitlines(), audit.stderr.splitlines(), strict=True):
        k, i, b, low, tol, _, _ = line.split()
        name2, low2, high, tol2, sec, *_ = log.split()
        require(key == k.decode() == name2.decode(), "key")
        require(case[:3] == (int(i), int(b), int(tol)) and low == low2 and tol == tol2, "record")
        require(int(low) <= int(high), "upper sample score")
        improvements.append(Fraction(int(low) - m, 2**42))
        overhead.append(Fraction((int(high) - int(low)) * 10**6, int(tol) * 2**42))
        elapsed += float(sec)
    print(name, len(rows), "differences from old lower bound", float(min(improvements)), float(max(improvements)),
          "worse", sum(d < 0 for d in improvements), "maximum sample gap / tol", float(max(overhead)),
          "fast CPU seconds per region", seconds/len(rows),
          "audit kernel CPU seconds per region", elapsed/len(rows), flush=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--size", type=int, default=0, help="sample size per batch, default all map 66 and 64 from each other batch")
    p.add_argument("--benchmark", action="store_true", help="time both checkers on the same map 66 sample only")
    args = p.parse_args()
    require(args.size >= 0 and sys.byteorder == "little", "size or byte order")
    with TemporaryDirectory() as d:
        work = Path(d)
        flags = ["g++", "-std=c++20", "-O3", "-march=native", "-ffp-contract=off", "-fno-math-errno"]
        if args.benchmark:
            subprocess.run([*flags, ROOT/"lens/price.cpp", "-o", work/"original"], check=True)
        for exe, extra in [("price", []), ("audit", ["-DSPEED_AUDIT"])]:
            subprocess.run([*flags, *extra, HERE/"price.cpp", "-o", work/exe], check=True)
        for group, rows in vectors(work, args.size):
            test(work, group, rows, args.benchmark)
            if args.benchmark:
                break
