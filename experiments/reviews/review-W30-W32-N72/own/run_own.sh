set -eu
# Independent checks for review-W30-W32-N72 (run from this directory).
clang -O2 -o band_check band_check.c && ./band_check 8 18 2 8 1 > band_plus_8_18.out
./band_check 8 24 2 10 1 > band_plus_8_24.out && ./band_check 8 24 2 10 -1 > band_minus_8_24.out
clang -O2 -o horizon horizon.c && ./horizon 10 24 3 1 > horizon_plus.out && ./horizon 10 24 3 -1 > horizon_minus.out && ./horizon 18 18 5 1 > horizon_5x.out
clang -O2 -o census census.c && ./census > census.out
clang -O2 -o allodd_inv allodd_inv.c && ./allodd_inv > allodd_inv.out
clang -O2 -o band_share band_share.c && ./band_share > band_share.out
python3 claim1.py > claim1.out
python3 claim2.py > claim2.out
