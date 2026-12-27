"""Finite deductions after the graph exclusions. No optimization is used."""

from collections import Counter
import itertools
from records import require
from stronger.filter import parse


def shells(word):
    parse(word)
    adj = [{ord(c) - 97 for c in r} for r in word.split(",")]
    degrees = list(map(len, adj))
    require(min(degrees) >= 4 and max(degrees) <= 7)
    a = degrees.count(4)
    b = degrees.count(7)
    require(a <= 3 and b <= 3)
    require(degrees.count(5) == 12 - 2 * a + b and degrees.count(6) == 13 + a - 2 * b)
    levels = []
    for i, ns in enumerate(adj):
        if degrees[i] == 4:
            require(sum(degrees[j] <= 5 for j in ns) <= 1)
        seen = {i}
        layer = seen
        sizes = []
        for _ in range(4):
            layer = set().union(*(adj[u] for u in layer)) - seen
            sizes.append(len(layer))
            seen = seen | layer
        require(len(seen) == 25)
        require(
            sizes[0] == degrees[i]
            and 7 <= sizes[1] <= 11
            and 6 <= sizes[2] <= 10
            and sizes[3] <= 5
        )
        require(sizes[1] == sum(degrees[j] - 4 for j in ns))
        levels.append(tuple(sizes))
    require(max(x[3] for x in levels) > 0)
    return (a, b), levels


def analyze(high, mixed, core=False):
    if core:
        require(len(high) == 206 and len(mixed) == 1147)
    distribution = Counter()
    vertices = Counter()
    all_words = list(itertools.chain(high.values(), mixed.values()))
    require(len(set(all_words)) == len(all_words))
    for word in all_words:
        key, h = shells(word)
        distribution[key] += 1
        vertices.update(h)
    print("Pairs (number of 4s, number of 7s)", dict(sorted(distribution.items())))
    print("Number of different shell size sequences", len(vertices))
    print("Diameter 4, degrees 4..7, at most three fours and three sevens.")
    print(
        "Second shell 7..11, third 6..10, fourth 0..5. Each four has at most one neighbor of degree 5."
    )
    return distribution, vertices
