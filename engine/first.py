"""Smaller proof ending immediately after the three universal labeling tables."""

import json, sys
from pathlib import Path
from enumerate import collect, require
from sift import verify, rawtext, ROOT
from stronger import filter as color


def first(raw, dest):
    ledger = json.loads((ROOT / "run/census.json").read_text())
    require(set(ledger) == {"high"} | {f"m{i:04}" for i in range(512)})
    for name, row in ledger.items():
        rec = collect(raw / (name + ".log"), raw / (name + ".out"))
        require(
            all(
                row[k] == rec[k] for k in ["stages", "hist", "tables", "open", "sha256"]
            )
        )
    print(
        "Compared 513 parts,",
        sum(x["stages"][-1] for x in ledger.values()),
        "scored,",
        sum(x["open"] for x in ledger.values()),
        "remaining",
        flush=True,
    )
    table = color.verify(ROOT / "stronger/third.json")
    labels = color.read_witnesses(ROOT / "stronger/high.txt")
    for word, z in labels.items():
        require(color.evaluate(table, word, z) >= 0)
    high = []
    removed = set()
    for i, line in enumerate((raw / "high.out").read_text().splitlines()):
        n, w = line.split()
        require(n == "25" and len(w) == 162)
        if w in labels:
            removed.add(w)
        else:
            high.append((i, w))
    require(removed == labels.keys() and len(removed) == 1550 and len(high) == 1458)
    mixed = []
    for lo in range(0, 512, 128):
        mixed += verify(raw, lo, lo + 128, ROOT / f"run/mixed{lo:03}.colors.xz")
    require(len(mixed) == 9931)
    dest.mkdir()
    (dest / "high.txt").write_text(rawtext(high))
    (dest / "mixed.txt").write_text(rawtext(mixed))
    print(
        "Open graphs",
        len(high),
        "+",
        len(mixed),
        "=",
        len(high) + len(mixed),
        flush=True,
    )
    print("This reduction leaves continuous cases open.")


if __name__ == "__main__":
    first(Path(sys.argv[1]), Path(sys.argv[2]))
