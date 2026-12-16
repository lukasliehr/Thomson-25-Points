"""Check the continuation of the exhaustive graph reduction on exact cyclic words."""

from pathlib import Path
import argparse, sys, hashlib, lzma, tempfile, subprocess
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INTS = 13 * 25 * 16 + 25 + 69 * (5 + 24)
U = 2438127603
SCALE = 1 << 42


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def words():
    result = {}
    for name in ["high", "mixed"]:
        raw = (ROOT / f"run/{name}_left.txt").read_text().splitlines()
        for row in raw:
            i, w = row.split()
            i = int(i)
            require(i not in result and len(w) == 162, "word list collision")
            result[i] = (name, w)
    require(len(result) == 1038, "bad input count")
    return result


def text_for(all_words):
    return "".join(f"{i} {w}\n" for i, (name, w) in sorted(all_words.items()))


def parse(payload):
    import io

    buf = io.BytesIO(payload)
    n = int(buf.readline())
    rows = {}
    for _ in range(n):
        pos = buf.tell()
        idx, tol = map(int, buf.readline().split())
        require(0 < tol <= 1000 and idx not in rows, "witness header")
        require(len(buf.read(INTS * 4)) == INTS * 4, "truncated matrix")
        rows[idx] = payload[pos : buf.tell()]
    require(len(rows) == n and n > 0 and buf.read() == b"", "malformed bundle")
    return rows


def combined(records):
    return f"{len(records)}\n".encode() + b"".join(records)


def product(data, rows):
    return hashlib.sha256(text_for(data).encode()).digest() + combined(
        [rows[i] for i in sorted(rows)]
    )


def subset(file, data):
    if not file:
        return data
    valid = set(int(x) for x in file.read_text().split())
    require(valid <= data.keys(), "bad subset")
    return {i: v for i, v in data.items() if i in valid}


def read_bundle(filename, source):
    payload = lzma.decompress(filename.read_bytes())
    require(
        hashlib.sha256(text_for(source).encode()).digest() == payload[:32],
        "wrong input digest",
    )
    records = parse(payload[32:])
    require(set(records) <= source.keys(), "witness with missing input")
    return records


def compile_verifier(exe):
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-march=native",
            str(HERE / "replay.cpp"),
            "-o",
            str(exe),
        ],
        check=True,
    )


def verify(records, source, jobs):
    require(
        jobs >= 1 and sys.byteorder == "little",
        "checker requires little endian and positive worker count",
    )
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        permitted = work / "words"
        permitted.write_text(text_for(source))
        exe = work / "replay"
        compile_verifier(exe)
        slices = min(jobs, len(records))
        keys = sorted(records)

        def replay(k):
            group = keys[k::slices]
            path = work / f"part{k}"
            path.write_bytes(combined([records[i] for i in group]))
            out = subprocess.check_output([exe, permitted, path], text=True)
            rows = [l.split() for l in out.splitlines()]
            require([int(r[0]) for r in rows] == group, "wrong replay output")
            require(
                all(len(r) == 5 and int(r[1]) * 10**7 > U * SCALE for r in rows),
                "nonpositive margin",
            )
            print("verified", len(rows), "rows in part", k, flush=True)
            return rows

        with ThreadPoolExecutor(slices) as p:
            rows = sum(p.map(replay, range(slices)), [])
        require(len(rows) == len(records), "count mismatch")
        return {int(i): int(b) for i, b, _, _, _ in rows}


def residual(source, proved):
    return {i: v for i, v in source.items() if i not in proved}


def summary(current):
    print(
        "Remaining",
        len(current),
        "including",
        sum(k == "high" for k, w in current.values()),
        "without a four",
    )
    print("The continuous global proof is still open.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--bundle", nargs="+", type=Path)
    parser.add_argument(
        "--tally",
        action="store_true",
        help="Assume all lower bounds were already checked separately",
    )
    args = parser.parse_args()
    data = words()
    bundles = args.bundle or sorted(HERE.glob("batch*.xz"))
    require(len(bundles) > 0, "missing bundles")
    all_rows = {}
    for filename in bundles:
        records = read_bundle(filename, data)
        require(not (all_rows.keys() & records.keys()), "repeated proof")
        all_rows.update(records)
    if not args.tally:
        verified = verify(all_rows, data, args.jobs)
        print("Smallest lower numerator", min(verified.values()), "on scale", SCALE)
    else:
        print("Counting only. Numerical checks were skipped.")
    print("Additional exclusions", len(all_rows))
    left = residual(data, all_rows)
    if not args.bundle:
        require(text_for(left) == (HERE / "left.txt").read_text(), "wrong residue")
    summary(left)


if __name__ == "__main__":
    main()
