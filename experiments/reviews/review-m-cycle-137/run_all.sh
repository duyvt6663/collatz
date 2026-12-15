#!/bin/sh
# Referee reproduction for review-m-cycle-137.  Run from this directory.  Needs a C compiler, GMP, Python 3.10+.
set -eu
GMP="-I/opt/homebrew/include -L/opt/homebrew/lib"
cc -O2 $GMP rises_gmp.c -lgmp -o rises_gmp
cc -O2 $GMP rises256.c -lgmp -o rises256
cc -O2 -DNL=5 $GMP rises_wide.c -lgmp -o rises_w5
# 0. small-N brute force vs both programs
python3 brute_small.py 18
for N in 5 8 12 16 18 22; do for r in 2 3 4 5; do ./rises256 $r $N 1 max 1 0 | cut -d" " -f1-4; done; done
# 1. the 17 maxima of short.txt (and two more triples); args: r N t0 claimedB witnessfile
while read r N B; do ./rises_gmp $r $N $((B-N-2)) $B wit_"$r"_"$N".hex; done < input_short17.txt
./rises_gmp 3 122 11 135 wit_3_122.hex; ./rises_gmp 3 498 12 512 wit_3_498.hex
python3 replay_witness_literal.py .
# 2. inputs of the m>=137 run that fit the budget (split into 14 parts k=0..13; take the max over parts)
#    ./rises_gmp 2 247533 14 247549 /dev/null 14 $k      (also 384012, 605117, 647476; 220 and triples 269..697 unsplit)
#    ./rises256 4 78 1 cycle 14 $k parts/starts_4_78_$k.txt   (also 4 81, 4 120, 4 125, 5 78; distinct: sort -u)
#    ./rises_w5 4 198 17 max 14 $k
# 3. the analytic certificate, independent of certificate.py
python3 indep_certificate.py input_short17.txt
python3 indep_certificate.py input_author_all.txt input_author_cycle_caps.txt
python3 indep_certificate.py variants/V8_all_referee_replicated_rises.txt variants/V8_all_referee_replicated_caps.txt
python3 trace_used.py input_author_all.txt 136 input_author_cycle_caps.txt
python3 misc_checks.py
