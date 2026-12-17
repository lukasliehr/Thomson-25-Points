#!/usr/bin/env bash
# Requires local and marked-pair bounds and the 25 verified words.
set -euo pipefail
cd "$(dirname "$0")/.."
jobs="${1:-4}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B tube/moments.py
python -B metricplus/centroid.py
python -B metricplus/inertia.py
python -B spectral/check.py
python -B spectral/box.py
python -B globalplus/support.py
python -B globalplus/radial.py
python -B globalplus/curvature.py
python -B globalplus/aggregate.py
python -B globalplus/spread.py
python -B stiffness/slice.py
python -B anchors/check.py --jobs "$((jobs<8 ? jobs : 8))"
python -B softplus/run.py --jobs "$((jobs<4 ? jobs : 4))"
python -B arcglobal/run.py --jobs "$((jobs<4 ? jobs : 4))"
python -B anchors/box.py
python -B anchors/balls.py
python -B anchors/solver.py
python -B anchors/prune.py
python -B completion/check.py --jobs "$((jobs<4 ? jobs : 4))"
echo 'Verified the 39-coordinate inverse and local classifications. The global comparison remains open.'
