"""Small independent checks on the residual words and edge-state elimination."""

from itertools import product
from pathlib import Path
import random, sys
from conditional import run
from layout import schema, ROOT, require

sys.path.insert(0, str(ROOT / "fast"))
from match import key


def test(word):
    # Force every variable outside a selected ten to zero by a penalty
    # exceeding the maximum possible sum of all finite scores.
    edges, faces = schema(word)
    rng = random.Random(25)
    chosen = rng.sample(range(69), 10)
    tables = [
        [
            rng.randrange(-999, 1000)
            if all(e in chosen or not (mask >> j & 1) for j, e in enumerate(face))
            else -(10**8)
            for mask in range(8)
        ]
        for face in faces
    ]
    payload = "0\n" + "".join(
        " ".join(map(str, (*f, *p))) + "\n" for f, p in zip(faces, tables)
    )
    dp = run(word, payload)
    explicit = {}
    for bits in product(range(2), repeat=10):
        b = dict(zip(chosen, bits))
        m = sum(bits)
        j = val = 0
        for f, p in zip(faces, tables):
            mask = sum(b.get(e, 0) << t for t, e in enumerate(f))
            k = mask.bit_count()
            j += k * (k - 1) // 2
            val -= p[mask]
        if j <= 4 and m + j <= 13:
            explicit[m, j] = min(val, explicit.get((m, j), 10**8))
    require(explicit == {k: v for k, v in dp.items() if v < 10**7}, "DP comparison")
    print(
        "Independent 1024-assignment comparison passed",
        len(explicit),
        "pairs of counters",
    )


def main():
    seen = set()
    for name in ["high", "mixed"]:
        for row in (ROOT / f"run/{name}_left.txt").read_text().splitlines():
            i, word = row.split()
            canon = key(word)[0]
            require(canon not in seen, "duplicate rooted map")
            seen.add(canon)
            if name == "high" and i == "60":
                test(word)
    print("Distinct maps up to all label permutations and reflection", len(seen))
    require(len(seen) == 1038, "graph count")


if __name__ == "__main__":
    main()
