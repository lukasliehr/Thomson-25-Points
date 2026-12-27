#!/usr/bin/env bash
# Run from a full checkout or the full source archive. See HANDOFF.md for scope.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
sha256sum --strict --quiet -c SHA256SUMS
python -B - <<'PY'
from collections import Counter
import csv
from fractions import Fraction
import json
import lzma
from pathlib import Path
import subprocess

manifest = [row.split("  ", 1)[1] for row in Path("SHA256SUMS").read_text().splitlines()]
if len(set(manifest)) != len(manifest):
    raise ValueError("Repeated path in SHA256SUMS")
if Path(".git").exists():
    tracked = set(subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0"))
    if set(manifest) != tracked - {"", "SHA256SUMS"}:
        raise ValueError("SHA256SUMS does not cover exactly the tracked inputs")
with open("rigorous/lower.csv", newline="") as src:
    ledger = list(csv.DictReader(src))
low = min(Fraction(int(r["numerator"]), 1 << int(r["binary_scale"])) for r in ledger)
if len(ledger) != 37 or sum(int(r["leaves"]) for r in ledger) != 4090 or low != Fraction(1072208558039214, 1 << 42):
    raise ValueError("Unexpected energy ledger")
with lzma.open("lens/open.jsonl.xz", "rt") as src:
    rows = list(map(json.loads, src))
counts = Counter(r["map"] for r in rows)
ids = {int(row.split()[0]) for row in Path("refined/left.txt").read_text().splitlines()}
if counts.keys() != ids or len({r["leaf"] for r in rows}) != len(rows):
    raise ValueError("Unexpected map list or repeated open leaf key")
print("Checked", len(manifest), "file digests. Stored energy floor", low)
print("Open regions by map", sorted(counts.items()))
PY
python -B rigorous/check.py --tally
python -B remaining/check.py --tally
python -B refined/check.py --tally
python -B closing/check.py --tally
python -B bridge/map66/check.py --inspect --original
python -B bridge/fours/verify.py --inspect
python -B bridge/hulls.py
python -B bridge/fours/frames.py
python -B bridge/frontier.py
python -B finish/check.py --inspect
python -B finish/hulls.py
python -B finish/frontier.py
python -B net/triangles.py
python -B lens/filter.py
python -B lens/union.py --inspect
python -B lens/leaf.py 60_1010100011 --matching 0
echo 'Handoff checks passed. Only one projection leaf was numerically replayed here.'
echo 'Use finish/direct.sh with a new scratch path for full verification of global optimality.'
