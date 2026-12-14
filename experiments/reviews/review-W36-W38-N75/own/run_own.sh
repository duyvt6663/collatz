#!/bin/sh
# Independent checks for review-W36-W38-N75. Run from this directory.
# ../verbatim must hold the W38 files plus gate.py (W35) and crossings.py (W26),
# and the outputs of the W38 run block (high.txt, compare.out).
set -eu
clang -O3 -o census census.c
./census 2 20 1 19 > census_plus_2_20.out          # 3x+1, k=2..20       (1.6 s)
./census 21 29 1 19 > census_plus.out              # 3x+1, k=21..29      (78 s wall, 14 s CPU, 0.55 GB)
./census 2 29 -1 19 > census_minus.out             # 3x-1 mirror, k=2..29 (82 s wall, 14 s CPU, 0.47 GB)
python3 small_exact.py ../verbatim 12 1 > small_exact_plus.out    # 78 s wall, 11 s CPU
python3 small_exact.py ../verbatim 12 -1 > small_exact_minus.out  # 13 s
python3 high29.py ../verbatim/high.txt ../verbatim/compare.out > high29.out   # 7 s
python3 w37_check.py ../verbatim census_plus_2_20.out census_plus.out > w37_check.out  # 7 s
python3 asymptotic.py > asymptotic.out             # 122 s wall, 37 s CPU
