"""Small-ring counts on the ASCII output of the cuts.c pilot."""

from collections import Counter
import sys


def keep(word):
    adj = [[ord(v) - 97 for v in ns] for ns in word.split(",")]
    deg = [len(row) for row in adj]
    if deg.count(4) >= 8:
        return 0
    for v, row in enumerate(adj):
        shell = {x for u in row for x in adj[u]} - set(row) - {v}
        q = sum(deg[u] - 4 for u in row)
        if q != len(shell) or q < 6:
            raise ArithmeticError("check two-ring lemma")
        if q + len(row) >= 24:
            return 1
    for row in adj:
        if len(row) == 8:
            w = "".join(str(deg[u]) for u in row)
            if any(
                k in w + w or k[::-1] in w + w
                for k in ["55666666", "56666666", "56766566"]
            ):
                return 2
    return 3


if __name__ == "__main__":
    count = Counter()
    for line in open(sys.argv[1]):
        _, word = line.split()
        count[keep(word)] += 1
    print(count)
