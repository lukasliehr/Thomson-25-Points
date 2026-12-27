#!/usr/bin/env bash
# Optional sample check of early pruning at the default split level.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=$(realpath -m "$1")
mkdir "$dest"
common=(-std=gnu11 -O3 -march=native -DMAXN=32 -I"$PWD/engine" -I"$PWD/census")
gcc "${common[@]}" -DPLUGIN=cuts.c engine/vendor/plantri.c -o "$dest/ordinary"
gcc "${common[@]}" -DPLUGIN=pilot.c engine/vendor/plantri.c -o "$dest/pruned"
g++ -std=c++17 -O3 -march=native engine/canon.cpp -o "$dest/canon"
cd "$dest"
export LC_ALL=C
for r in 731 6037 19; do
    for cmd in ordinary pruned; do
        ./"$cmd" -c4a 25 "$r/10000" "$cmd.$r.out"
        ./canon <"$cmd.$r.out" | sort > "$cmd.$r.sorted"
    done
    cmp "ordinary.$r.sorted" "pruned.$r.sorted"
    wc -l "ordinary.$r.sorted"
done
