#!/usr/bin/env bash
# Requires the preceding graph, local and projection proofs (see README.md).
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
jobs="${1:-8}"
python -B bridge/map66/check.py --jobs "$jobs"
python -B bridge/cover/check.py --jobs "$jobs"
python -B bridge/fours/verify.py --jobs "$jobs"
python -B bridge/hulls.py
python -B bridge/fours/frames.py
python -B bridge/stress/check.py
python -B bridge/geometry/verify_box.py
python -B bridge/frontier.py
python -B bridge/rank/check.py
python -B bridge/rank/check.py --mode eight
python -B bridge/rank/box.py
python -B bridge/rank/entry.py
echo 'Verified the 11-map checkpoint. Continue with finish/replay.sh.'
