#!/usr/bin/env bash
# Requires the earlier mathematics and verified 1,038 words.
set -euo pipefail
cd "$(dirname "$0")/.."
jobs="${1:-12}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B consistency/check.py --jobs "$jobs"
python -B frontier/check.py --jobs "$jobs"
python -B enclosure/check.py --jobs "$jobs" --exclusions-only
python -B enclosure/structure.py
python -B rigorous/check.py --jobs "$jobs" --exclusions-only
python -B remaining/check.py --jobs "$jobs"
python -B remaining/shape.py
bash compact/analytic.sh "$jobs"
python -B refined/hulls.py --compact --jobs "$((jobs<32 ? jobs : 32))"
python -B refined/frame.py --compact
python -B refined/geometry.py --compact
