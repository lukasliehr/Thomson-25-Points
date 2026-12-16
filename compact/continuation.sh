#!/usr/bin/env bash
# Requires the checked 11,389 words from engine/first.sh in DEST/residual.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=$(realpath -m "$1")
jobs="${2:-12}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B metricplus/check.py --jobs "$((jobs<16 ? jobs : 16))" --residual "$dest/residual" --output "$dest/filtered"
python -B metricplus/finish.py "$dest/filtered" --jobs "$((jobs<64 ? jobs : 64))"
bash compact/from1038.sh "$jobs"
