"""Identify graph records up to relabeling and reversal of every cyclic order."""

import sys
from pathlib import Path

from records import HERE, load_words, read, records, require


def key(word):
    adj = [[ord(c) - 97 for c in r] for r in word.split(",")]
    best = None
    for v, a in enumerate(adj):
        if len(a) != 5:
            continue
        for pos in range(5):
            for sense in (1, -1):
                order = [v]
                head = [pos]
                ids = {v: 0}
                parts = []
                for idx, i in enumerate(order):
                    p = head[idx]
                    x = adj[i]
                    row = []
                    for j in range(len(x)):
                        w = x[(p + sense * j) % len(x)]
                        if w not in ids:
                            ids[w] = len(ids)
                            order.append(w)
                            head.append(adj[w].index(i))
                        row.append(ids[w])
                    parts.append(bytes(row))
                require(len(parts) == 25)
                code = tuple(parts)
                if best is None or code < best[0]:
                    best = code, order, sense
    require(best is not None)
    return best


def check(a, b, permutation, sign):
    require(
        len(permutation) == 25
        and set(permutation) == set(range(25))
        and sign in (1, -1)
    )
    first = a.split(",")
    second = b.split(",")
    require(len(first) == len(second) == 25)
    for i, adj in enumerate(first):
        h = "".join(chr(97 + permutation[ord(x) - 97]) for x in adj)
        g = second[permutation[i]][::sign]
        require(len(g) == len(h) and h in g + g)


def main(path):
    accepted = {i for i, w, _ in records(read(HERE / "fullerenes.xz"), True)}
    entries = {}
    for i, word in load_words(HERE.parent / "graphs/fullerenes.txt").items():
        code, p, s = key(word)
        entries[code] = (i, word, p, s)
    print("line,fullerene_id,excluded,orientation,permutation")
    for j, line in enumerate(Path(path).read_text().splitlines()):
        n, word = line.split()
        if max(map(len, word.split(","))) > 6:
            continue
        code, q, t = key(word)
        i, orig, p, s = entries[code]
        perm = [q[p.index(u)] for u in range(25)]
        check(orig, word, perm, s * t)
        print(
            j, i, int(i in accepted), s * t, "".join(chr(97 + x) for x in perm), sep=","
        )


if __name__ == "__main__":
    main(sys.argv[1])
