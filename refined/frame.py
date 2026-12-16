"""One triangulated template with a few independent diagonal choices."""

from pathlib import Path
import sys, argparse
from collections import Counter
from itertools import combinations

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "flips"))
from check import words, edge_set, transport
from maps import all_edges, read, write, parse, flip, require
from match import check as isomorphic


def verify(data, path, k):
    base = data[1911]
    require(base == words(ROOT / "graphs/fullerenes.txt")[8400], "reference")
    g = read(base)
    links = {e[:2]: e for e in all_edges(g)}
    faces = {tuple(sorted(f)) for f, t in parse(base)}
    p = {}
    for line in path.read_text().splitlines():
        i, t = line.split()
        i = int(i)
        require(
            i in data
            and i not in p
            and len(t) == 25
            and len(set(t)) == 25
            and all("a" <= x <= "y" for x in t),
            "labelling",
        )
        p[i] = tuple(ord(x) - 97 for x in t)
    require(set(p) == set(data), "coverage")
    E = {i: set(transport(P, edge_set(data[i]))) for i, P in p.items()}
    common = set.intersection(*E.values())
    free = sorted(set(links) - common)
    require(len(common) == 69 - k and len(free) == k, "common edge count")
    require(
        all(sum(set(e) <= set(f) for e in free) <= 1 for f in faces), "paired triangles"
    )
    opp = {e: tuple(sorted(links[e][2:])) for e in free}
    require(
        len(set(opp.values())) == k and not set(opp.values()) & set(links),
        "replacement edges",
    )
    print("Independent diagonal choices", list(opp.items()))
    used = set()
    unchanged = faces.copy()
    lengths = []
    for i, P in sorted(p.items()):
        h = g
        bits = ""
        for e in free:
            bit = e not in E[i]
            bits += "1" if bit else "0"
            if bit:
                current = next(q for q in all_edges(h) if q[:2] == e)
                require(tuple(sorted(current[2:])) == opp[e], "changed quadrilateral")
                h = flip(h, current)
        require(bits not in used, "duplicate choices")
        used.add(bits)
        z = write(h)
        require(E[i] == edge_set(z), "edge alignment")
        # A cyclic match of the first link fixes the common sense of every link.
        r = "".join(chr(97 + P[j]) for j in read(data[i])[0])
        b = z.split(",")[P[0]]
        isomorphic(data[i], z, P, 1 if r in b + b else -1)
        unchanged &= {tuple(sorted(f)) for f, _ in parse(z)}
        D = [
            [0 if a == b else 1 if b in h[a] else 25 for b in range(25)]
            for a in range(25)
        ]
        for t in range(25):
            for a in range(25):
                for b in range(25):
                    D[a][b] = min(D[a][b], D[a][t] + D[t][b])
        lengths.append([D[a][b] for a, b in combinations(range(25), 2)])
        print(i, bits)
    require(
        len(unchanged) == 46 - 2 * k and len(set.union(*E.values())) == 69 + k,
        "common faces and pairs",
    )
    hist = Counter(s.count("1") for s in used)
    require(max(hist) <= 3, "number changed")
    print("Numbers by flip count", dict(sorted(hist.items())))
    print(
        "Common edges",
        len(common),
        "common triangular cells",
        len(unchanged),
        "permanent nonedges",
        231 - k,
    )
    print(
        "Minimum graph distances in this frame",
        dict(sorted(Counter(map(min, zip(*lengths))).items())),
    )
    if k == 7:
        from check import index

        D = {59, 60, 73, 1912}
        graph = index(data)
        for i in sorted(set(data) - D):
            candidates = [(e, j) for e, (j, p, d) in graph[i].items() if j in D]
            require(candidates, "one-flip comparison")
            print("One flip", i, *candidates[0])
    return common, unchanged, lengths


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compact", action="store_true")
    a = p.parse_args()
    if a.compact:
        verify(words(ROOT / "remaining/left.txt"), HERE / "frame25.txt", 8)
    else:
        verify(words(HERE / "left.txt"), HERE / "frame.txt", 7)
