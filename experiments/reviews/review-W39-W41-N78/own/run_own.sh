set -eu
# Own, independent checks for review-W39-W41-N78 (python3 3.15, Apple clang). Each run < 1 min except w39_check.py -1 (~32 s).
python3 w39_check.py 1  > w39_check.out        # W39: 4-bit example, transfer lemma, 2^n-1 example, sharp criterion, M_n construction + inequalities
python3 w39_check.py -1 > w39_check_minus.out  # the same for 3x-1 (label +1); sufficiency half of the sharp criterion is expected to fail
python3 w40_paths.py    > w40_paths.out        # 72 steps / 60 odd / 12 even; the 19 contributors: band, q_j, total pairs, pairs in last q_j groups
python3 w40_backward.py > w40_backward.out     # own step-by-step backward search with a total pair budget
python3 w40_backward_validate.py > w40_backward_validate.out   # validation vs forward truth (k=5..11, both signs) + budgets 6..8 at the top crossing
clang -O2 -o residues_int residues_int.c
for q in 12 14 15; do for r in 0 1 2; do ./residues_int $q $r 1; done; done > residues_int.out
for q in 14 15; do for r in 0 1 2; do ./residues_int $q $r -1; done; done >> residues_int.out
clang -O2 -o residues_dp residues_dp.c
(./residues_dp 12 8; ./residues_dp 14 8; ./residues_dp 15 8) > residues_dp.out
(python3 w40_census.py 1 8 18; python3 w40_census.py -1 8 18) > w40_census.out
