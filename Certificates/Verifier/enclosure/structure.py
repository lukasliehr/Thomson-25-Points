"""Finite deductions after all exclusions, with no numerical optimization."""

from pathlib import Path
from collections import Counter
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "fast"))
from records import load_words, require
from engine.invariants import shells
from match import key
from itertools import combinations


def check(filename):
    data = load_words(filename)
    codes = set()
    counts = Counter()
    links = Counter()
    profiles = Counter()
    for i, w in data.items():
        code = key(w)[0]
        require(code not in codes)
        codes.add(code)
        (a, b), rows = shells(w)
        require(0 <= a <= 1 and 0 <= b <= 1)
        counts[a, b] += 1
        d = list(map(len, w.split(",")))
        for v, (row, profile) in enumerate(zip(w.split(","), rows)):
            require(
                7 <= profile[1] <= 10 and 6 <= profile[2] <= 9 and 0 <= profile[3] <= 4
            )
            profiles[profile] += 1
            if len(row) in (4, 7):
                link = tuple(sorted(d[ord(u) - 97] for u in row))
                links[len(row), link] += 1
                if len(row) == 4:
                    require(link == (6, 6, 6, 6 + b))
    require(len(data) > 0 and 60 in data)
    print("Distinct final maps", len(codes), flush=True)
    print("By (number of 4s, number of 7s)", dict(sorted(counts.items())))
    print("Link degree multisets", dict(sorted(links.items())))
    print(
        "Shell size ranges",
        [(min(q[i] for q in profiles), max(q[i] for q in profiles)) for i in range(4)],
    )
    print("The 4 and 7, whenever both are present, are adjacent.")


if __name__ == "__main__":
    check(Path(__file__).with_name("left.txt"))
