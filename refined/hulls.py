"""Verify forbidden flat configurations against an independent hull enumeration."""

from pathlib import Path
import argparse, csv, io, lzma, subprocess, sys
from tempfile import TemporaryDirectory
from collections import Counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "flips"))
from check import words
from maps import require
from rigorous.hulls import classes
from enclosure.codec import decode


def replay(paths, jobs, source):
    with TemporaryDirectory() as d:
        path = Path(d)
        exe = path / "flat"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                HERE / "prove.cpp",
                "-pthread",
                "-o",
                exe,
            ],
            check=True,
        )

        def run(p):
            x = path / p.stem
            raw = decode(lzma.decompress(p.read_bytes()))
            x.write_bytes(raw)
            require(raw.startswith(b"1\n"), "tree count")
            out = subprocess.check_output([exe, source, x, str(jobs)], text=True)
            require(len(out.splitlines()) == 1, "one report")
            return out

        reports = list(map(run, paths))
    return reports


def filter_hulls(data, reports):
    h = classes(data, independent=True)
    rd = csv.DictReader(io.StringIO(h))
    rows = list(rd)
    lookup = {(int(r["map"]), r["remove"]): r for r in rows}
    require(len(lookup) == len(rows), "duplicate representative")
    for s in reports:
        i, v, n, m, *pairs = map(int, s.split())
        require(
            2 * m == len(pairs) and n > 0 and v * 10**7 > 2438127603 * 2**42,
            "flat price",
        )
        key = " ".join(f"{a}-{b}" for a, b in zip(pairs[::2], pairs[1::2]))
        require((i, key) in lookup, "unidentified flat state")
        row = lookup.pop((i, key))
        require(int(row["quads"]) == m, "number of flat facets")
        print("Forbidden flat choice", i, key, "leaves", n, "numerator", v)
    final = list(lookup.values())
    counts = Counter(int(t["quads"]) for t in final)
    require(max(counts) <= 3, "four quadrilaterals")
    if len(data) == 19:
        deg = Counter(
            (
                tuple(map(len, t.split(","))).count(4),
                tuple(map(len, t.split(","))).count(7),
            )
            for t in data.values()
        )
        require(deg == {(0, 0): 12, (1, 0): 2, (0, 1): 5}, "triangulations by degree")
        require(
            all(int(r["fours"]) + int(r["sevens"]) <= 1 for r in final),
            "exceptional degrees",
        )
        for r in final:
            if r["quads"] == "3":
                require(
                    r["fours"] == r["sevens"] == "0" and r["max_incidence"] == "1",
                    "triple of quadrilaterals",
                )
            if r["adjacent"] != "0":
                require(
                    r["map"] == "1911" and r["remove"] == "17-23 21-24", "adjacency"
                )
        require(
            counts[1] == 49 and counts[2] in (45, 46) and counts[3] == 11,
            "unsplit hulls",
        )
        print(
            "At most one exceptional degree. Three quadrilaterals are vertex-disjoint."
        )
    else:
        require(len(data) == 25 and counts == {1: 68, 2: 70, 3: 26}, "compact hulls")
    stream = io.StringIO()
    out = csv.DictWriter(stream, fieldnames=rd.fieldnames, lineterminator="\n")
    out.writeheader()
    out.writerows(final)
    print(
        "Simplicial maps",
        len(data),
        "remaining unsplit hull counts",
        dict(sorted(counts.items())),
    )
    print("Total possible hulls", len(data) + len(final))
    return stream.getvalue()


def run(jobs, compact):
    require(sys.byteorder == "little" and 1 <= jobs <= 64, "machine")
    source = ROOT / "remaining/left.txt" if compact else HERE / "left.txt"
    data = words(source)
    raw = (HERE / ("four.txt" if compact else "flat.txt")).read_text().splitlines()
    files = [s.split(maxsplit=1)[0] for s in raw]
    require(
        all(f.isdigit() for f in files) and len(set(files)) == len(files), "record IDs"
    )
    paths = [HERE / f"flat{f}.xz" for f in files]
    reports = replay(paths, jobs, source)
    require([k + " " + v.strip() for k, v in zip(files, reports)] == raw, "flat ledger")
    out = filter_hulls(data, reports)
    if compact:
        require(len(data) == 25 and len(paths) == 3, "compact cases")
    else:
        require(out == (HERE / "hulls.csv").read_text(), "hull ledger")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--compact", action="store_true")
    a = p.parse_args()
    run(a.jobs, a.compact)
