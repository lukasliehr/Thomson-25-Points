"""Generate and inspect the degree 5/6 census from plantri ASCII output."""
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).parent
DATA = HERE / "fullerenes.txt"


def words():
    return {int(i): s for i, s in (line.split() for line in DATA.read_text().splitlines())}


def census(source):
    stats = Counter()
    rows = []
    with open(source) as stream:
        for index, line in enumerate(stream):
            n, word = line.split()
            d = [len(s) for s in word.split(",")]
            if len(d) != int(n) or len(d) != 25 or sum(d) != 138 or min(d) < 5:
                raise ValueError(f"Bad plantri row {index}")
            stats[max(d), d.count(7)] += 1
            if max(d) == 6:
                rows.append(f"{index} {word}\n")
    print("minimum degree ≥ 5", sum(stats.values()))
    print("maximum degree ≤ 8", sum(v for (m, h), v in stats.items() if m <= 8))
    print("maximum degree ≤ 7, by number of heptagons",
          [sum(v for (m, h), v in stats.items() if m <= 7 and h == j) for j in range(7)])
    if len(rows) != 116:
        raise ValueError("unexpected census size")
    if DATA.exists() and DATA.read_text() != ''.join(rows):
        raise ValueError("enumeration differs from fullerenes.txt")
    DATA.write_text("".join(rows))


def candidate():
    import networkx as nx
    path = HERE.parent / "local" / "faces.txt"
    faces = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    H = nx.Graph()
    for a in faces:
        H.add_edges_from(zip(a,a[1:]+a[:1]))
    a,b,c,d = next(x for x in faces if len(x)==4)
    for i,j in [(a,c),(b,d)]:
        H.add_edge(i,j)
        hits = []
        for idx,w in words().items():
            K = nx.Graph((v,ord(t)-97) for v,s in enumerate(w.split(',')) for t in s)
            if nx.is_isomorphic(H,K):
                hits.append(idx)
        print(f"candidate diagonal {(i,j)}, graph indices {hits}")
        H.remove_edge(i,j)


if __name__ == "__main__":
    if len(sys.argv)>1: census(sys.argv[1])
    candidate()
