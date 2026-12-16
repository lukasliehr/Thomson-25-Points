#!/usr/bin/env bash
# Full replay of the completed reductions, including graph generation.
# First argument must be a new local scratch directory.
set -euo pipefail
shopt -s inherit_errexit
cd "$(dirname "$0")/.."
dest=$(realpath -m "$1")
jobs="${2:-8}"
mkdir "$dest"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B verify.py --research
bash engine/build.sh "$dest/build" engine/vendor
python -B engine/enumerate.py "$dest/build/cascade" "$dest/census" --mod 512 --jobs "$jobs" --nice 4
python -B engine/first.py "$dest/census" "$dest/residual"
python -B metricplus/check.py --jobs "$((jobs<16 ? jobs : 16))" --residual "$dest/residual" --output "$dest/filtered"
python -B metricplus/finish.py "$dest/filtered" --jobs "$((jobs<64 ? jobs : 64))"
python -B patterns/layout.py
python -B patterns/audit.py
python -B patterns/conditional.py

bash advance.sh "$jobs"
