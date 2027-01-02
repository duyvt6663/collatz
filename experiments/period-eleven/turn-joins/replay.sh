#!/bin/sh
set -eu
cd "$(dirname "$0")"
for f in joins.py ladder/grid.py low/families.py low/parents.py price.py low/cap.py stress/paths.py
do
    python3 -I -B "$f"
done
if [ "${1:-}" = "--blocks" ]; then
    out=$(mktemp -d)
    trap 'rm -f "$out/blocks" "$out/replay"; rmdir "$out"' EXIT
    "${CXX:-c++}" -O3 -std=c++17 stress/blocks.cpp -o "$out/blocks"
    "$out/blocks" >"$out/replay"
    cmp stress/blocks.out "$out/replay"
fi
