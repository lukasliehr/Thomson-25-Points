"""Simultaneous flips of diagonals in flat facets, and short map paths to a reference."""

from maps import read, write, all_edges, signature, flip, parse, require, key, ROOT
from match import check
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def words(p):
    a = {}
    for row in Path(p).read_text().splitlines():
        i, w = row.split()
        require(int(i) not in a, "repeated index")
        a[int(i)] = w
    return a


def index(data):
    labels = {}
    sig = set()
    for i, w in data.items():
        parse(w)
        d = list(map(len, w.split(",")))
        require(4 <= min(d) and max(d) <= 7 and 5 in d, "degree conditions")
        code, order, eps = key(w)
        require(code not in labels, "duplicate graph")
        labels[code] = i, order, eps
        sig.add(signature(read(w)))
    transitions = {}
    for i, w in data.items():
        G = read(w)
        ops = {}
        for e in all_edges(G):
            u, v, a, b = e
            if min(len(G[u]), len(G[v])) == 4 or max(len(G[a]), len(G[b])) == 7:
                continue
            X = flip(G, e)
            if signature(X) not in sig:
                continue
            word = write(X)
            code, order, eps = key(word)
            if code not in labels:
                continue
            j, P, eta = labels[code]
            perm = tuple(P[order.index(k)] for k in range(25))
            check(word, data[j], perm, eps * eta)
            ops[(u, v)] = (j, perm, tuple(sorted([a, b])))
        transitions[i] = ops
    return transitions


def transport(P, S):
    return frozenset(tuple(sorted((P[i], P[j]))) for i, j in S)


def edge_set(w):
    return {(x, y) for x, y, a, b in all_edges(read(w))}


def distances(hubs, ref, ops):
    good = {i: (i, tuple(range(25)), ()) for i in ref}
    for k in range(4):
        new = {}
        for i, f in ops.items():
            if i in good:
                continue
            for e, (j, p, d) in f.items():
                if j in good:
                    center, P, path = good[j]
                    new[i] = center, tuple(P[t] for t in p), ((e, j),) + path
                    break
        good.update(new)
    for i, (center, P, path) in good.items():
        shared = len(transport(P, edge_set(hubs[i])) & edge_set(hubs[center]))
        require(shared >= 69 - len(path), "edge transport")
    return good


def combinatorics(S, adj):
    # Components are the triangulated polygons. S is the set of omitted diagonals.
    a = set(S)
    sizes = []
    while a:
        q = [a.pop()]
        for e in q:
            for t in adj[e] & a:
                a.remove(t)
                q.append(t)
        sizes.append(len(q) + 3)
    return tuple(sorted(sizes))


def superset(data, T, faces, ban=None, report=None):
    if ban is None:
        ban = set()
    # Frontier sets can only extend smaller admissible subsets.
    fam = {i: {frozenset()} for i in data}
    counts = Counter()
    hist = Counter()
    for n in range(1, 14):
        current = set()
        for i, small in fam.items():
            for S in small:
                lo = max(S) if S else (-1, -1)
                for e in T[i]:
                    if e <= lo:
                        continue
                    q = S | {e}
                    if not all(q - {t} in small for t in S):
                        continue
                    d = [len(row) for row in data[i].split(",")]
                    for x, y in q:
                        d[x] -= 1
                        d[y] -= 1
                    if min(d) < 3 or d.count(3) > 3:
                        continue
                    j = sum(len(t & q) * (len(t & q) - 1) // 2 for t in faces[i])
                    if j > 4 or n + j > 13:
                        continue
                    if (i, q) not in ban:
                        current.add((i, q))
        while True:
            remove = set()
            for i, S in current:
                for e in S:
                    j, P, new = T[i][e]
                    if (j, transport(P, S - {e} | {new})) not in current:
                        remove.add((i, S))
                        break
            if not remove:
                break
            current -= remove
        if not current:
            break
        if report:
            report(T, current, n)
        print(
            "diagonals",
            n,
            "possible labeled sets in representatives",
            len(current),
            flush=True,
        )
        fam = defaultdict(set)
        for i, S in current:
            fam[i].add(S)
            adj = {e: set().union(*(t - {e} for t in faces[i] if e in t)) for e in S}
            pat = combinatorics(S, adj)
            counts[pat] += 1
            deg = list(map(len, data[i].split(",")))
            for x, y in S:
                deg[x] -= 1
                deg[y] -= 1
            hist[(len(S), deg.count(3), deg.count(4), deg.count(7))] += 1
            require(
                deg.count(3) == 0 and deg.count(4) <= 2 and deg.count(7) <= 1,
                "hull profile",
            )
            if len(S) == 4:
                require(deg.count(7) == 0, "four quads with a seven")
    print(
        "Hull degree profiles (omitted, threes, fours, sevens)",
        dict(sorted(hist.items())),
    )
    return counts


def run(path, gen=False, ban=None, report=None):
    data = words(path)
    hubs = words(HERE / "hub.txt")
    require(data.items() <= hubs.items(), "missing hub")
    original = words(ROOT / "graphs/fullerenes.txt")
    require(
        all(hubs[i] == original[k] for i, k in [(60, 430), (59, 429), (1320, 6066)]),
        "reference matching",
    )
    T = index(hubs)
    for title, ref, limit in [
        ("candidate", [60], 3),
        ("saddle", [59], 3),
        ("centers", [60, 59, 1320], 3),
        ("nearby", [60, 986, 29400066], 2),
    ]:
        dist = distances(hubs, ref, T)
        require(data.keys() <= dist.keys(), "missing path")
        hist = Counter(len(dist[i][2]) for i in data)
        print("reference indices", ref, dict(sorted(hist.items())), flush=True)
        if gen:
            out = HERE / (title + ".txt")
            out.write_text(
                "".join(
                    f"{i} {dist[i][0]} "
                    + "".join(chr(97 + k) for k in dist[i][1])
                    + " "
                    + ",".join(f"{u}-{v}>{j}" for (u, v), j in dist[i][2])
                    + "\n"
                    for i in sorted(data)
                )
            )
        require(max(hist) <= limit, "distance")
    T = {
        i: {e: op for e, op in tab.items() if op[0] in data}
        for i, tab in T.items()
        if i in data
    }
    faces = {
        i: [{tuple(sorted(k)) for k in combinations(f, 2)} for f, _ in parse(w)]
        for i, w in data.items()
    }
    counts = superset(data, T, faces, ban, report)
    print("possible polygon lists", dict(sorted(counts.items())), flush=True)
    return counts


if __name__ == "__main__":
    from proofs import exclusions

    ref = HERE / "intermediate.txt"
    final = ROOT / "enclosure/left.txt"

    require(words(final).items() <= words(ref).items(), "missing intermediate")
    ban = exclusions(ref)
    counts = run(final, "--write" in sys.argv, ban)
    require(
        all(max(seq) == 4 and len(seq) <= 4 for seq in counts), "flat classification"
    )
    print("All nonsimplicial facets are quadrilaterals. There are at most four.")
