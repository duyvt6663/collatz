#!/bin/sh
# Usage: sh run_level.sh ROW LEVEL SIEVE(1|0)   -> hist_ROW-LEVEL-sSIEVE.txt and its analysis
set -e
cd "$(dirname "$0")"
row="$1"; level="$2"; sv="$3"
tag="$row-$level-s$sv"
python3 -B tables.py "$row" "$level" "tab-$row-$level" > /dev/null
mkdir -p "hist-$tag"
for t in tab-$row-$level/*.tab; do echo "$t"; done | xargs -P 6 -I{} sh -c 'b=$(basename "$1" .tab); ./count "$1" "$2" > "$3/$b.txt"' _ {} "$sv" "hist-$tag"
cat hist-$tag/*.txt > "hist-$tag.txt"
python3 -B analyze.py "$row" "$level" "hist-$tag.txt"
