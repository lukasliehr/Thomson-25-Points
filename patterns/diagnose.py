"""Diagnostic only. Fit coordinates on the remaining words, then release the penalty."""

from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import csv, sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "graphs"))
from trial import fit


def probe(row):
    name, index, word = row
    degrees = list(map(len, word.split(",")))
    result = [name, index, degrees.count(4), degrees.count(7)]
    try:
        energy, h, weak, released, _ = fit(word)
        return [*result, f"{energy:.12f}", f"{h:.9g}", int(weak), f"{released:.12f}"]
    except (AssertionError, FloatingPointError, ValueError):
        return [*result, "", "", "", ""]


if __name__ == "__main__":
    words = []
    for key in ["high", "mixed"]:
        for row in (ROOT / f"run/{key}_left.txt").read_text().splitlines():
            index, word = row.split()
            words.append((key, index, word))
    output = csv.writer(sys.stdout, lineterminator="\n")
    output.writerow(
        [
            "branch",
            "index",
            "fours",
            "sevens",
            "trial_energy",
            "max_signed_volume",
            "near_flat",
            "released_energy",
        ]
    )
    with ProcessPoolExecutor(max_workers=int(sys.argv[1])) as pool:
        for record in pool.map(probe, words, chunksize=4):
            output.writerow(record)
