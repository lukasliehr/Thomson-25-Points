#!/usr/bin/env bash
# Run from anywhere. The first argument must name a new scratch directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if (( $# < 1 || $# > 2 )); then
    echo "Usage: bash Certificates/replay.sh NEW_DIRECTORY [JOBS]" >&2
    exit 2
fi
jobs=${2:-8}
if ! [[ "$jobs" =~ ^([1-9]|1[0-6])$ ]]; then
    echo "Choose a worker count from 1 through 16." >&2
    exit 2
fi
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
mkdir -- "$1"
dest=$(cd "$1" && pwd)
python -B "$here/unpack.py" "$dest/proof"
cd "$dest/proof"
bash finish/direct.sh "$dest/run" "$jobs"
