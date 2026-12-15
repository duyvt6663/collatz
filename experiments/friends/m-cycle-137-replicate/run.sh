#!/bin/sh
# Full, expensive regeneration. Replaces the search and replay logs.
set -eu
cd "$(dirname "$0")"
sh build.sh pair windows mult verify
sh pairs.sh > pair-slices.log
sh small.sh > small.log
sh triples.sh > triples.log
sh longer.sh > longer.log
sh diagnostic.sh > repeat.log 2> multiplicity.log
python3 -B controls.py > controls.log
python3 -B proof.py > proof.log
python3 -B compare.py > comparison.log
