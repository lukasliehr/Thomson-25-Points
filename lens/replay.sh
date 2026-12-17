#!/usr/bin/env bash
# Requires the 19-map reduction and the proofs in compact/analytic.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
jobs="${1:-8}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B net/price.py --jobs "$((jobs<12 ? jobs : 12))"
python -B net/triangles.py
python -B net/boxes.py --jobs "$((jobs<8 ? jobs : 8))"
python -B net/inverse.py
python -B lens/corridor.py --jobs "$((jobs<14 ? jobs : 14))"
python -B lens/unlabelled.py --jobs "$((jobs<10 ? jobs : 10))"
python -B lens/filter.py
python -B lens/check.py --jobs "$((jobs<32 ? jobs : 32))"
python -B lens/check.py --fine --jobs "$((jobs<32 ? jobs : 32))"
python -B lens/union.py --jobs "$((jobs<32 ? jobs : 32))"
echo 'Verified the distance bounds and the chord corridor. Global optimality remains open.'
