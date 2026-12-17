"""Reconstruct the retained sphere from a tree of 19 oriented triangles."""

from pathlib import Path
import sys
from functools import lru_cache
from fractions import Fraction as Q

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from net.price import choices, HERE
from refined.geometry import read_cases
from anchors.balls import A, require, eye
from center.omitbox import square

V = set(range(25))
LOW = A(".5838")
HIGH = A("1.168")
DET = A(".138")


def edge(a, b):
    return min(a, b), max(a, b)


def faces(word, P):
    """All cyclic triples in one of the two orientations."""
    f = {
        (P[i], P[ord(u) - 97], P[ord(row[k - 1]) - 97])
        for i, row in enumerate(word.split(","))
        for k, u in enumerate(row)
    }
    require(
        len(f) == 3 * 46
        and all((b, c, a) in f and (a, c, b) not in f for a, b, c in f),
        "face orientations",
    )
    return f


def check_plan(base, moves):
    require(len(moves) == 19, "19 triangles")
    i, j, _ = moves[0]
    old = {i, j}
    depth = {edge(i, j): 0}
    lengths = [edge(i, j)]
    for a, b, c in moves:
        require(a != b and edge(a, b) in depth and c not in old, "triangle attachment")
        old.add(c)
        for e in [edge(a, c), edge(b, c)]:
            depth[e] = depth[edge(a, b)] + 1
            lengths.append(e)
    require(
        old == V - set(b for a, b in base) and len(lengths) == len(set(lengths)) == 39,
        "parameter count",
    )
    require(max(depth.values()) <= 9, "depth")
    return tuple(lengths)


@lru_cache(maxsize=1)
def plans():
    w, p = read_cases(False)
    sets = {i: faces(x, p[i]) for i, x in w.items()}
    T = choices(8)
    seen = set()
    out = []
    for line in (HERE / "triangles.txt").read_text().splitlines():
        k, *tri = line.split()
        k = int(k)
        require(0 <= k < len(T) and all(len(f) == 3 for f in tri), "layout")
        moves = tuple(tuple(ord(l) - 97 for l in f) for f in tri)
        source = check_plan(T[k], moves)
        bysign = {}
        for i, F in sets.items():
            seq = tuple(
                1 if (a, b, c) in F else -1 if (b, a, c) in F else 0
                for a, b, c in moves
            )
            if not all(seq):
                continue
            normalized = tuple(u * seq[0] for u in seq)
            bysign.setdefault(normalized, []).append(i)
            seen.add((i, k))
        require(len(bysign) == 1, "one consistent choice of orientation")
        signs, ids = next(iter(bysign.items()))
        out.append((k, T[k], moves, source, signs, tuple(sorted(ids))))
    require(
        len(out) == 22 and seen == {(i, k) for i in w for k in range(8)},
        "all graph-matching pairs",
    )
    return out


def clip(x, a, b):
    require(x.is_finite(), "finite intervals")
    l = max(x.lower(), a.lower())
    h = min(x.upper(), b.upper())
    if l > h:
        raise ValueError("incompatible lengths")
    return l.union(h)


def angle(t):
    return (1 - square(t)).sqrt()


def reverse(frame, t):
    # Unit tangent at the second endpoint pointing back at the first one.
    a, b, c = frame
    s = angle(t)
    return [
        [t * x + s * y for x, y in zip(a, b)],
        [s * x - t * y for x, y in zip(a, b)],
        [-z for z in c],
    ]


def turn(frame, t, x, y, sign):
    # t=A.B, x=A.C and y=B.C
    a, b, c = frame
    den = angle(t) * angle(x)
    co = clip((y - t * x) / den, A(-1), A(1))
    disc = clip(1 + 2 * t * x * y - square(t) - square(x) - square(y), DET * DET, A(1))
    si = sign * clip(disc.sqrt() / den, DET, A(1))
    return [
        a,
        [co * u + si * v for u, v in zip(b, c)],
        [co * v - si * u for u, v in zip(b, c)],
    ]


def reconstruct(plan, r):
    """r is a dict of chord intervals in template labels. ValueError means an impossible interval intersection."""
    k, row, moves, keys, signs, _ = plan
    require(set(r) == set(keys), "edges")
    t = {e: 1 - square(clip(r[e], LOW, HIGH)) / 2 for e in keys}
    i, j, _ = moves[0]
    initial = eye(3).tolist()
    frames = {(i, j): initial, (j, i): reverse(initial, t[edge(i, j)])}
    rows = {i: initial[0], j: frames[j, i][0]}
    for (a, b, c), sgn in zip(moves, signs):
        v, x, y = t[edge(a, b)], t[edge(a, c)], t[edge(b, c)]
        for u, w, l, h, s in [(a, b, x, y, sgn), (b, a, y, x, -sgn)]:
            frame = turn(frames[u, w], v, l, h, s)
            frames[u, c] = frame
            frames[c, u] = reverse(frame, l)
        rows[c] = [clip(v1, v2, v2) for v1, v2 in zip(frames[c, a][0], frames[c, b][0])]
    return rows


def guard():
    require(Q(".812") * Q(".5838") ** 2 / 2 > Q(".138"), "volume")
    require(
        1 - (1 - Q(".5838") ** 2 / 2) ** 2 > Q(".55") ** 2 and Q("1.168") ** 2 < 2,
        "base",
    )
    require((1 - Q(".037") / Q("3.1")) ** 2 > Q(".976"), "inverse divisor")
    require(
        Q(".988") ** 2 > Q(".976") and Q(".988") + 4 * Q("5.2") / 5000 < Q(".993"),
        "grid size",
    )


if __name__ == "__main__":
    guard()
    table = plans()
    for j, (k, row, moves, keys, signs, ids) in enumerate(table):
        print(j + 1, k + 1, *ids)
    print("22 domains in 39 chord lengths cover all 152 graph-matching pairs.")
