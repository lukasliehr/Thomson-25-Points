#!/usr/bin/env bash
# Continue after the earlier 1,038 graph checkpoint in run/
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
jobs="${1:-8}"
python -B short/verify.py
python -B tube/moments.py
python -B tube/geometry.py
python -B tube/verify.py
python -B tube/box.py
python -B forces/check.py
python -B consistency/check.py --jobs "$jobs"
python -B frontier/check.py --jobs "$jobs"
python -B enclosure/check.py --exclusions-only --jobs "$jobs"
python -B enclosure/structure.py
python -B flips/check.py
python -B reach/replay.py
python -B facets/verify.py --jobs "$((jobs < 32 ? jobs : 32))"
python -B focus/check.py --jobs "$((jobs < 32 ? jobs : 32))"
python -B dual/check.py
python -B rigorous/check.py --jobs "$jobs"
python -B rigorous/paths.py
python -B rigorous/hulls.py
python -B rigorous/diagonals.py --jobs "$((jobs < 16 ? jobs : 16))"
python -B focus/rows.py --jobs "$((jobs < 32 ? jobs : 32))"
python -B focus/individual.py --jobs "$((jobs < 32 ? jobs : 32))"
python -B reach/caps.py
python -B reach/box.py
python -B remaining/check.py --jobs "$jobs"
python -B remaining/shape.py
bash compact/analytic.sh "$jobs"
python -B center/check.py
python -B center/balls.py
python -B center/recover.py
