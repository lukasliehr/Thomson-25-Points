"""Combinatorial and geometric checks for measurements in arbitrary labels."""
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from lens.unlabelled import embeddings, fingerprint, A, edges, height, edge_list, words, require

CHANGES = ((0, 6), (3, 11), (22, 23))


def faces(rotation):
    return {tuple(sorted((i, u, v))) for i, ring in enumerate(rotation)
            for u, v in zip(ring, ring[1:] + ring[:1])}


def plan(width, debug=False, expected=None):
    intervals = {}
    for k, e in enumerate(edges):
        x = 1000 * height(k, A(0))
        lo = 5 * int((float(x.mid()) - width) / 5)
        hi = 5 * (1 + int((float(x.mid()) + width) / 5))
        require(lo < x - width and hi > x + width)
        intervals[e] = (max(580, lo), min(1175, hi))
    if expected is not None:
        require(expected == (list(edges), [s for e in edges for s in intervals[e]]))
    mandatory = [e for e in edges if e not in CHANGES]
    require(all(intervals[e][1] <= 925 for e in mandatory))
    table = words()
    start = faces(fingerprint(table[60], tuple(range(25))))
    require(len(start) == 46)
    changes = {}
    affected = set()
    for e in CHANGES:
        pair = {f for f in start if set(e) <= set(f)}
        require(len(pair) == 2)
        alt = tuple(sorted(set.union(*(set(f) for f in pair)) - set(e)))
        require(alt not in edges)
        changes[e] = alt, pair, {tuple(sorted((*alt, i))) for i in e}
        for f in pair:
            affected.update(combinations(f, 2))
    require(len(set.union(*(p for _, p, _ in changes.values()))) == 6)
    others = sorted(set(combinations(range(25), 2)) - set(edges))
    lower = dict.fromkeys(others, 2000)
    seen = set()
    for i, word in table.items():
        for p in embeddings(mandatory, [], edge_list(word)):
            f = faces(fingerprint(word, p))
            if (i, frozenset(f)) in seen:
                continue
            seen.add((i, frozenset(f)))
            trial = start.copy()
            for e, (alt, before, after) in changes.items():
                if after <= f:
                    trial -= before
                    trial |= after
            require(trial == f)
            graph = set(e for tri in f for e in combinations(tri, 2))
            dist = [[0 if j == k else 1 if tuple(sorted((j, k))) in graph else 25 for k in range(25)] for j in range(25)]
            for j in range(25):
                for a in range(25):
                    for b in range(25):
                        dist[a][b] = min(dist[a][b], dist[a][j] + dist[j][b])
            for e in others:
                d = dist[e[0]][e[1]]
                lower[e] = min(lower[e], [0, 580, 925, 1200, 1500, 1750][min(5, d)])
    require(len(seen) == 8)

    # The crossed diagonal in one of these quadrilaterals must have
    # opposite ends on opposite sides of the measured diagonal's plane.
    for e, (alt, before, _) in changes.items():
        u, v = e
        j, k = alt
        sides = [e] + [tuple(sorted((i, l))) for i in alt for l in e]
        domain = [intervals[z] for z in sides]

        def prove(domain, depth=0):
            a, b, c, d, h = [A(lo).union(A(hi)) / 1000 for lo, hi in domain]
            aa = a * a

            def point(b, c):
                bb, cc = b * b, c * c
                x = (2 - (bb + cc) / 2) / (4 - aa).sqrt()
                y = (cc - bb) / (2 * a)
                z2 = 1 - x * x - y * y
                if not z2 > 0:
                    return None
                det = 4 * bb * cc - (bb + cc - aa) * (bb + cc - aa)
                if not aa * bb * cc < A(".607") ** 2 * det:
                    return None
                return x, y, z2.sqrt()

            left, right = point(b, c), point(d, h)
            if left and right:
                delta = [x - y for x, y in zip(left, right)]
                if sum(z * z for z in delta) < A(".5838") ** 2:
                    return left[2] + right[2]
            require(depth < 28)
            r = max(range(5), key=lambda r: domain[r][1] - domain[r][0])
            lo, hi = domain[r]
            mid = (lo + hi) // 2
            require(lo < mid < hi)
            y = prove(domain[:r] + [(lo, mid)] + domain[r+1:], depth + 1)
            z = prove(domain[:r] + [(mid, hi)] + domain[r+1:], depth + 1)
            return y.union(z)

        min_chord = prove(domain)
        l = int(float(min_chord.lower()) * 1000) - 1
        require(min_chord > A(l) / 1000)
        lower[alt] = max(lower[alt], l)
        if debug:
            print(e, alt, "lower", l, flush=True)
    # Disable the pressure on uncertain faces unless both local
    # signed angles are nonnegative on the measured side intervals.
    disabled = []
    for e in sorted(affected):
        for f in start:
            if not set(e) <= set(f):
                continue
            other = set(combinations(f, 2)) - {e}
            if intervals[e][1] ** 2 > sum(intervals[p][0] ** 2 for p in other):
                disabled.append(edges.index(e))
                break
    if debug:
        print("disabled", disabled, "opposite bounds", {e: v for e, v in lower.items() if v < 925})
    return disabled, [lower[p] for p in others]


if __name__ == "__main__":
    plan(45, True)
