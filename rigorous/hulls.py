"""Enumerate the remaining possible hulls before choosing their flat diagonals."""

import csv
from collections import Counter
import io
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "flips"))
from check import index, words, superset
from maps import read, write, parse, all_edges, require, key
from match import check as isomorphism


def classes(source, *, independent=False):
    require(source.items() <= words(ROOT / "enclosure/left.txt").items(), "input words")
    transitions = index(source)
    faces = {
        i: [{tuple(sorted(k)) for k in combinations(f, 2)} for f, _ in parse(w)]
        for i, w in source.items()
    }
    survivors = {}

    def collect(_, current, n):
        # The 69-map theorem already excludes more than four.
        if n > 4:
            require(not independent, "five or more possible flat diagonals")
            return
        for i, S in sorted(current, key=lambda z: (z[0], sorted(z[1]))):
            g = read(source[i])
            corners = {e[:2]: set(e) for e in all_edges(g)}
            quads = [corners[e] for e in S]
            require(
                all(len(t & S) <= 1 for t in faces[i]), "overlapping diagonal triangles"
            )
            for u, v in S:
                g[u].remove(v)
                g[v].remove(u)
            d = list(map(len, g))
            require(5 in d and min(d) >= 4 and max(d) <= 7, "hull degrees")
            require(sum(d) == 2 * (69 - n), "wrong edge count")
            hit = max(sum(k in face for face in quads) for k in range(25))
            adjacent = any(len(a & b) == 2 for a, b in combinations(quads, 2))
            if d.count(7):
                require(hit == 1, "two quadrilaterals meeting with a seven")
            if d.count(4) == 2:
                require(adjacent, "two fours without adjacent quadrilaterals")
            if n == 4:
                require(hit <= 2, "three quadrilaterals meeting")
            w = write(g)
            code, p, s = key(w)
            normal = write(code)
            isomorphism(w, normal, [p.index(k) for k in range(25)], s)
            row = (
                n,
                i,
                " ".join(f"{u}-{v}" for u, v in sorted(S)),
                d.count(4),
                d.count(7),
                hit,
                int(adjacent),
                normal,
            )
            if code in survivors:
                before = survivors[code]
                require(
                    before[0] == n and before[3:] == row[3:],
                    "inconsistent hull invariants",
                )
            else:
                survivors[code] = row

    superset(source, transitions, faces, report=collect)
    rows = sorted(survivors.values())
    print(
        "Possible hull counts by number of quadrilaterals",
        dict(sorted(Counter(r[0] for r in rows).items())),
        flush=True,
    )
    stream = io.StringIO()
    out = csv.writer(stream, lineterminator="\n")
    out.writerow(
        [
            "quads",
            "map",
            "remove",
            "fours",
            "sevens",
            "max_incidence",
            "adjacent",
            "hull",
        ]
    )
    out.writerows(rows)
    return stream.getvalue()


if __name__ == "__main__":
    data = classes(words(HERE / "left.txt"))
    require(data == (HERE / "hulls.csv").read_text(), "hull ledger")
