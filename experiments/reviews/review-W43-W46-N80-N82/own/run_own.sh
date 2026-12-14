#!/bin/sh
# Independent checks for W43-W46 (nothing imported from the author's code). Run from this directory.
set -eu
python3 w43_own.py 1  > w43_own.out          # W43 family, own lift + own W36/W28 tests, 3x+1
python3 w43_own.py -1 > w43_own_minus.out    # same for the 3x-1 mirror
python3 w43_asymptotics.py > w43_asymptotics.out   # W33 word count ratio; coarse growing-h bound
cc -O2 -o census census.c && ./census 10 29 > census.out   # exact D_k(2^(k+h)), R(k,h), S_k
python3 w44_small.py > w44_small.out         # reduction, six-gap, base-9/8 tree, mirror
cc -O2 -o w44_mitm w44_mitm.c && { ./w44_mitm test; ./w44_mitm count; ./w44_mitm min; } > w44_mitm.out
python3 w45_own.py 1  > w45_own.out          # W45 family rebuilt, replayed; multiplicity; identities
python3 w45_own.py -1 > w45_own_minus.out
cc -O2 -o w45_exact w45_exact.c -lm && { ./w45_exact 4 8 28 1; ./w45_exact 6 8 28 1; ./w45_exact 6 8 28 -1; } > w45_exact.out
rm -f census w44_mitm w45_exact
