#!/bin/bash
# The full run at X0 = 2075 * 2^60, Y = 3781 * 2^60: classes to depth 100, the tree split at depth 34
# among sixteen workers. Compile first:  cc -O2 -Wall -o seg seg.c
# Usage: ./run_full.sh OUTPUT_FOLDER     then: python3 sum_full.py OUTPUT_FOLDER
set -u
cd "$(dirname "$0")" || exit 1
out="${1:?give an output folder, for example out/rerun}"
mkdir -p "$out"
date -u +"start %Y-%m-%dT%H:%M:%SZ" > "$out/meta.txt"
for w in $(seq 0 15); do
  ( /usr/bin/time -p ./seg 2075 60 3781 100 34 16 "$w" > "$out/w$w.out" 2> "$out/w$w.err"; echo "exit $?" >> "$out/w$w.out" ) &
done
wait
date -u +"end %Y-%m-%dT%H:%M:%SZ" >> "$out/meta.txt"
