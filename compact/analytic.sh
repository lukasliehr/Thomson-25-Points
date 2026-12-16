#!/usr/bin/env bash
# Requires the local, marked-pair, support and cofacial bounds.
set -euo pipefail
cd "$(dirname "$0")/.."
jobs="${1:-4}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B tube/moments.py
python -B metricplus/centroid.py
python -B metricplus/inertia.py
python -B spectral/check.py
python -B spectral/box.py
python -B chartplus/check.py --jobs "$((jobs<4 ? jobs : 4))"
python -B chartplus/linear.py
python -B chartplus/box.py
python -B center/check.py --boost-only
python -B center/domain.py
python -B center/omit.py
python -B center/omitbox.py
python -B center/neighborhood.py
python -B stiffness/check.py
python -B stiffness/modes.py
echo 'The 42-coordinate reduction has passed. The global comparison remains open.'
