"""Combine integer triangle scores at consistent edge states, keeping two additive counts."""

import numpy as np
from layout import require, schema, order, plan, ROOT
import lzma, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

BAD = -(1 << 58)
CUTOFF = 2438127603
SCALE = 1 << 42


def run(word, text):
    lines = text.splitlines()
    require(len(lines) == 47, "incomplete conditional tables")
    base = int(lines[0])
    _, faces = schema(word)
    tables = {}
    for i, (face, line) in enumerate(zip(faces, lines[1:])):
        p = list(map(int, line.split()))
        require(len(p) == 11 and tuple(p[:3]) == face, "wrong face")
        require(max(map(abs, p[3:])) < 1 << 51, "large prices")
        scores = {}
        for mask, v in enumerate(p[3:]):
            k = mask.bit_count()
            key = (0, k * (k - 1) // 2)
            if key not in scores:
                scores[key] = np.full(8, BAD, dtype=np.int64)
            scores[key][mask] = v
        tables[i] = face, scores

    def merge(out, key, v):
        if key not in out:
            out[key] = v.copy()
        else:
            np.maximum(out[key], v, out=out[key])

    for step, (ids, bag) in enumerate(plan(faces, order(faces))):
        masks = np.arange(1 << len(bag))
        value = {(0, 0): np.zeros(len(masks), dtype=np.int64)}
        for idx in ids:
            keys, part = tables.pop(idx)
            code = np.zeros(len(masks), dtype=np.int64)
            for k, e in enumerate(keys):
                code |= ((masks >> bag.index(e)) & 1) << k
            costs = {key: x[code] for key, x in part.items()}
            out = {}
            for (n, r), a in value.items():
                for (m, t), b in costs.items():
                    if n + m + r + t > 13 or r + t > 4:
                        continue
                    y = a + b
                    y[(a == BAD) | (b == BAD)] = BAD
                    merge(out, (n + m, r + t), y)
            value = out
        out = {}
        for (m, r), a in value.items():
            for s in (0, 1):
                if m + s + r <= 13:
                    merge(out, (m + s, r), a[s::2])
        tables[46 + step] = bag[1:], out
    require(len(tables) == 1 and tables[114][0] == (), "unfinished elimination")
    return {k: base - int(v[0]) for k, v in tables[114][1].items() if v[0] != BAD}


def report(result):
    # beta = 3/10. Each output is an upward-rounded bound for the
    # squared discrepancy relative to the exact reference, in millionths.
    ceilings = {}
    for (m, j), bound in sorted(result.items()):
        gap = CUTOFF * SCALE - bound * 10**7
        ceilings[m, j] = (gap + 3 * SCALE - 1) // (3 * SCALE) + 1
        print(m, j, bound, ceilings[m, j])
    require((1, 0) in ceilings, "missing incumbent status")
    print("Maximum", max(ceilings.values()))
    return ceilings


def main():
    require(sys.byteorder == "little", "use a little-endian host")
    sys.path.insert(0, str(ROOT / "contraction"))
    from kernel import A, central, dot, edges

    src = ROOT / "graphs/fullerenes.txt"
    word = dict(l.split() for l in src.read_text().splitlines())["430"]
    raw = lzma.decompress((ROOT / "cells/aggregate.xz").read_bytes())
    centers = raw.split(b"\n", 70)
    require(len(centers) == 71 and centers[0] == b"300 22", "bad coefficient")
    P = central(0)[0]
    for (i, j), r in zip(edges, centers[1:70]):
        u, v, t = map(int, r.split())
        require(
            (u, v) == (i, j)
            and abs(dot(P[i], P[j]) - A(t) / 100000000) < A("0.0000000051"),
            "bad reference",
        )
    with TemporaryDirectory() as work:
        here = Path(work)
        path = here / "data"
        path.write_bytes(b"300 10" + raw[6:])
        exe = here / "prices"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                str(ROOT / "patterns/prices.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        tables = subprocess.check_output([exe, "430", src, path], text=True)
        ceilings = report(run(word, tables))
        require(max(ceilings.values()) <= 514315, "aggregate bound")


if __name__ == "__main__":
    main()
