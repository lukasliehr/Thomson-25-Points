"""Combine independently checked exclusions on the fixed 3008 high.out rows."""

import argparse
import csv
import hashlib
import json
import sys
import tempfile
from pathlib import Path

import match
from records import HERE, load_words, read, records, require
from verify import verify

sys.path.append(str(HERE.parent))
from stronger import filter as transfer

SHA = "5db141e66780763c241d99708b96f373ccbd68703a2cd7d6bef5defcd92cb124"
STRONG = HERE.parent / "stronger"
FULL = HERE.parent / "graphs/fullerenes.txt"


def high(path=None):
    raw = Path(path).read_bytes() if path else read(HERE / "high.out.xz")
    require(hashlib.sha256(raw).hexdigest() == SHA)
    words = {}
    for i, row in enumerate(raw.decode("ascii").splitlines()):
        n, w = row.split()
        require(n == "25" and len(w) == 162)
        words[i] = w
    require(len(words) == 3008 and len(set(words.values())) == 3008)
    return words


def prior(words, full=False):
    # Excluding a relabeling only requires verifying a supplied permutation.
    original = load_words(FULL)
    certified = {
        i
        for i, w, _ in records(read(HERE / "fullerenes.xz"), True)
        if original.get(i) == w
    }
    require(len(certified) == 75)
    matched = set()
    with open(HERE / "mapping.csv") as f:
        for row in csv.DictReader(f):
            i, j = int(row["line"]), int(row["fullerene_id"])
            match.check(
                original[j],
                words[i],
                [ord(c) - 97 for c in row["permutation"]],
                int(row["orientation"]),
            )
            require(int(row["excluded"]) == int(j in certified))
            if j in certified:
                matched.add(i)
    require(len(matched) == 64)
    with tempfile.TemporaryDirectory() as tmp:
        if full:
            verify(HERE / "fullerenes.xz", original, True, Path(tmp))
    # Invoke the existing verified transfer table and recompute each integer bound.
    path = STRONG / "third.json"
    table = transfer.verify(path) if full else json.loads(path.read_text())
    labels = transfer.read_witnesses(STRONG / "high.txt")
    for w, c in labels.items():
        require(transfer.evaluate(table, w, c) >= 0)
    removed = {i for i, w in words.items() if w in labels}
    require(len(removed) == len(labels) == 1550)
    require(
        "".join(f"25 {w}\n" for i, w in words.items() if i not in removed)
        == (STRONG / "left.out").read_text()
    )
    return removed, matched


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--input", type=Path, help="Require this exact regenerated high.out"
    )
    parser.add_argument(
        "--output", type=Path, help="Write the numbered unresolved rows here"
    )
    parser.add_argument(
        "--join-only",
        action="store_true",
        help="Assume the transfer table and both bundles have been verified separately",
    )
    args = parser.parse_args()
    words = high(args.input)
    removed, matched = prior(words, not args.join_only)
    extra = {}
    for i, w, _ in records(read(HERE / "medium.xz"), False):
        require(w == words[i] and i not in removed | matched)
        extra[i] = w
    with tempfile.TemporaryDirectory() as tmp:
        if not args.join_only:
            verify(HERE / "medium.xz", words, False, Path(tmp))
    remaining = "".join(
        f"{i} {w}\n"
        for i, w in words.items()
        if i not in removed | matched and i not in extra
    )
    require(remaining == (HERE / "residual.txt").read_text())
    if args.output:
        args.output.write_text(remaining)
    print(
        f"{len(words)} rows, {len(removed)} transfers, {len(matched - removed)} additional fullerene matches, {len(extra)} additional matrix witnesses, {len(remaining.splitlines())} unresolved"
    )


if __name__ == "__main__":
    main()
