#!/bin/sh
set -eu
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$HERE"
mkdir -p out

python3 -m unittest -v test_residue_recount.py 2>&1 | tee out/tests.txt
python3 residue_recount.py --k 0 --compare --json out/k0_off.json 2>&1 | tee out/baseline.txt
for k in 12 16 20 24 28 32; do
    python3 residue_recount.py --k "$k" --compare --json "out/k${k}.json" \
        2>&1 | tee "out/k${k}.txt"
done
python3 make_table.py 2>&1 | tee out/c_table_stdout.txt
