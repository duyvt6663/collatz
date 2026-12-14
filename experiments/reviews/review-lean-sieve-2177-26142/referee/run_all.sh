#!/bin/sh
# Reproduce every referee number. Run from anywhere; about 1 minute on one core per row.
set -e
cd "$(dirname "$0")"
REPO=../../../..
clang++ -O3 -std=c++17 -Wall -Wextra count.cpp -o count
# main recount at the claimed levels, compared with the 84 Lean certificates and the Cover chains
sh run_level.sh A 2177 1 > /dev/null
sh run_level.sh B 26142 1 > /dev/null
python3 -B analyze.py A 2177 hist-A-2177-s1.txt $REPO/Collatz/WindowSieveCells.lean $REPO/Collatz/CyclesSieve.lean > out_main_A2177.txt
python3 -B analyze.py B 26142 hist-B-26142-s1.txt $REPO/Collatz/WindowSieveCells.lean $REPO/Collatz/CyclesSieve.lean > out_main_B26142.txt
# sieve off at the same levels, and one unit lower with the sieve on
sh run_level.sh A 2177 0 > out_A2177_sieve_off.txt
sh run_level.sh B 26142 0 > out_B26142_sieve_off.txt
sh run_level.sh A 2176 1 > out_A2176.txt
sh run_level.sh B 26141 1 > out_B26141.txt
# round two (W27WindowBound, 2,323) certificates
python3 -B tables.py A 2323 tab-A-2323-r2 1024 246 5248 12 > /dev/null
mkdir -p hist-A-2323-r2
for t in tab-A-2323-r2/*.tab; do echo "$t"; done | xargs -P 6 -I{} sh -c 'b=$(basename "$1" .tab); ./count "$1" 0 > hist-A-2323-r2/$b.txt' _ {}
cat hist-A-2323-r2/*.txt > hist-A-2323-r2.txt
python3 -B round2_compare.py hist-A-2323-r2.txt $REPO/Collatz/WindowCells.lean > out_round2.txt
python3 -B signtest.py > out_signtest.txt
python3 -B lo_check.py > out_lo_check.txt
echo ok
