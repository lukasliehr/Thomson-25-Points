#!/usr/bin/env bash
# Full graph generation, compact exclusions, 42-coordinate reductions.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=$(realpath -m "$1")
jobs="${2:-12}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
bash engine/first.sh "$dest" "$jobs"
bash compact/continuation.sh "$dest" "$jobs"
