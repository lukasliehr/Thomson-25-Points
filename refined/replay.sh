#!/usr/bin/env bash
# Requires the 25-map list and compact/analytic.sh, including the local comparisons.
set -euo pipefail
cd "$(dirname "$0")/.."
jobs="${1:-8}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B refined/check.py --jobs "$jobs"
python -B refined/hulls.py --jobs "$((jobs<32 ? jobs : 32))"
python -B refined/frame.py
python -B refined/geometry.py
python -B anchors/check.py --jobs "$((jobs<10 ? jobs : 10))" --refined
python -B refined/local.py --jobs "$((jobs<4 ? jobs : 4))"
bash lens/replay.sh "$jobs"
