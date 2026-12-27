#!/usr/bin/env bash
# Standalone route starting with a fresh census. See README.md for the mathematics.
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
dest=$(realpath -m "$1")
jobs="${2:-8}"
bash engine/first.sh "$dest" "$jobs"
python -B metricplus/check.py --jobs "$((jobs<16 ? jobs : 16))" --residual "$dest/residual" --output "$dest/filtered"
python -B metricplus/finish.py "$dest/filtered" --jobs "$((jobs<64 ? jobs : 64))"
python -B metricplus/inertia.py
python -B softplus/run.py --jobs "$((jobs<4 ? jobs : 4))"
python -B arcglobal/run.py --jobs "$((jobs<4 ? jobs : 4))"
outer=()
if [[ -d bridge/cover/packed ]]; then
    outer=(--packed bridge/cover/packed)
fi
python -B bridge/cover/check.py --jobs "$jobs" "${outer[@]}"
python -B bridge/enlarge/verify.py --jobs "$jobs"
python -B bridge/weak/proof.py --jobs "$jobs"
python -B bridge/weak/outer.py --jobs "$jobs"
python -B bridge/stress/check.py
python -B finish/earlier.py --jobs "$jobs"
python -B finish/check.py --complete --jobs "$jobs"
echo 'All stages passed. No triangulation remains for a different minimizing orbit.'
