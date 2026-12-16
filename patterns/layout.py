"""Variable elimination on the two-valued state of each Delaunay edge."""

from pathlib import Path
from collections import Counter
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from stronger.filter import require, parse


def schema(word):
    adj = word.split(",")
    edges = sorted(
        (i, ord(c) - 97) for i, a in enumerate(adj) for c in a if ord(c) - 97 > i
    )
    idx = {e: k for k, e in enumerate(edges)}
    require(len(idx) == 69, "edge count")

    def edge(i, j):
        return idx[tuple(sorted((i, j)))]

    triangles = [(edge(j, k), edge(k, i), edge(i, j)) for (i, j, k), opp in parse(word)]
    require(
        Counter(e for t in triangles for e in t) == Counter({i: 2 for i in range(69)}),
        "edge multiplicity",
    )
    return edges, triangles


def order(triangles):
    nb = [set() for _ in range(69)]
    for face in triangles:
        for i in face:
            nb[i].update(set(face) - {i})
    live = set(range(69))
    sequence = []

    def score(i):
        s = nb[i]
        fill = sum(len(s - nb[j]) - 1 for j in s)
        return fill, len(s), i

    while live:
        i = min(live, key=score)
        live.remove(i)
        sequence.append(i)
        for j in nb[i]:
            nb[j] = (nb[j] | nb[i]) - {j, i}
    return sequence


def plan(triangles, seq):
    require(sorted(seq) == list(range(69)), "permutation")
    active = {i: set(t) for i, t in enumerate(triangles)}
    for step, e in enumerate(seq):
        ids = [i for i, t in active.items() if e in t]
        u = set().union(*(active.pop(i) for i in ids))
        require(e in u, "empty elimination")
        u.remove(e)
        active[step + 46] = u
        yield ids, (e, *sorted(u))
    require(len(active) == 1 and not next(iter(active.values())), "final scalar")


def measure():
    widths = Counter()
    worst = (0, None)
    total = 0
    for name in ["high", "mixed"]:
        for row in (ROOT / f"run/{name}_left.txt").read_text().splitlines():
            i, word = row.split()
            _, faces = schema(word)
            sizes = [len(s) for _, s in plan(faces, order(faces))]
            widths[max(sizes)] += 1
            work = sum(2**b for b in sizes)
            total += work
            worst = max(worst, (work, (name, i)))
            if name == "high" and i == "60":
                print("430", max(sizes), work, flush=True)
    print("Maximum bag sizes", dict(sorted(widths.items())))
    print("Worst graph in entries", worst)
    print("Total binary entries", total)


if __name__ == "__main__":
    measure()
