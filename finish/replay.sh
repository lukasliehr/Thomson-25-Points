#!/usr/bin/env bash
# Requires the earlier local and eight-shell proofs, separation, inertia,
# global support, the two short-edge checks and the eleven starting words.
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
jobs="${1:-8}"
python -B bridge/enlarge/verify.py --jobs "$jobs"
python -B bridge/weak/proof.py --jobs "$jobs"
python -B bridge/weak/outer.py --jobs "$jobs"
python -B finish/check.py --complete --jobs "$jobs"
python -B finish/hulls.py
python -B finish/frontier.py
