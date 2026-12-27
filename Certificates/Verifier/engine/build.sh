#!/usr/bin/env bash
# Verify the tables and build against the included plantri 5.8.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=$(realpath -m "$1")
src=$(realpath "${2:-engine/vendor}")
printf "3f70de5a3cacc78b2ed25b6a257588da94a518d8ae1dae74bcd0bf259cea07e8  %s/plantri.c\n" "$src" | sha256sum --check
mkdir -p "$dest"
python -B bulk/header.py "$dest/prices.h"
gcc -std=gnu11 -O3 -march=native -DMAXN=32 -DPLUGIN=cascade.c -I"$PWD/engine" "$src/plantri.c" -c -o "$dest/plantri.o"
g++ -std=c++17 -O3 -march=native -I"$dest" engine/judge.cpp "$dest/plantri.o" -o "$dest/cascade"
g++ -std=c++17 -O3 -march=native -I"$dest" -DPRICE_PILOT engine/judge.cpp -o "$dest/reprice"
