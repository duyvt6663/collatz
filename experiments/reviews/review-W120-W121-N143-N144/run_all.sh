#!/bin/sh
# Re-runs every script of this review (about 4 minutes in total, < 100 MB).
set -e
cd "$(dirname "$0")/author" && python3 w120_replay.py && python3 w121_reproduction.py
cd ../mine
python3 lists_int.py 1 && python3 lists_int.py -1          # writes lists_plus.pkl / lists_minus.pkl
python3 markfree_dfs.py 22 1 && python3 markfree_dfs.py 20 -1
python3 segments_all.py 15 1 && python3 segments_all.py 13 -1
python3 constants_w120_w121.py
python3 boundary_and_mirror_cycles.py 20
