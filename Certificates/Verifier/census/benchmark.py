"""Numerical pilot on survivors of combinatorial filters."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from graphs.search import Dual, initialize, grid, np
from collections import Counter

if __name__ == "__main__":
    words = [line.split()[1] for line in open(sys.argv[1])]
    stats = [Counter(len(t) for t in s.split(",")) for s in words]
    inds = [i for i, row in enumerate(stats) if row[4] <= 7]
    n = int(sys.argv[2])
    sample = np.random.default_rng(202625).choice(inds, n, replace=False)
    start, scale = initialize()
    coarse = grid(0.08)
    fine = grid(0.02, 6)
    validation = grid(0.009, validate=True)
    for index in sample[int(sys.argv[3]) :: int(sys.argv[4])]:
        word = words[index]
        case = Dual(word, scale)
        x = case.fit(start, coarse, [(2e-4, 250), (2e-5, 250)])
        x = case.fit(x, fine, [(4e-5, 130)] * 2 + [(4e-6, 150)] * 3)
        score = case.score(x, validation)
        print(
            index,
            *[stats[index][j] for j in range(4, 9)],
            round(case.score(x, fine), 8),
            round(score, 8),
            flush=True,
        )
