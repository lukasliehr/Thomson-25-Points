#!/usr/bin/env bash
# Smaller replay stopping at the three labeling tables.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=$(realpath -m "$1")
jobs="${2:-8}"
mkdir "$dest"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B verify.py
python -B joint/check.py
python -B link/check.py
python -B short/verify.py
bash engine/build.sh "$dest/build"
python -B engine/enumerate.py "$dest/build/cascade" "$dest/census" --mod 512 --jobs "$jobs" --nice 4
python -B engine/first.py "$dest/census" "$dest/residual"
