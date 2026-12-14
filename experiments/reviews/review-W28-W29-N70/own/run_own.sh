set -eu
# Referee's independent checks (run from this directory). Each step < 2.5 min, < 0.6 GB.
clang -O3 -o indep indep.c
./indep 1 29 > plus29.out        # 3n+1, all levels 2..29  (~20 s)
./indep -1 29 > minus29.out      # 3n-1 mirror, levels 2..29 (~18 s)
./indep 1 30 30 > plus30.out     # ~24 s
./indep 1 31 31 > plus31.out     # ~48 s
./indep 1 32 32 > plus32.out     # ~80 s CPU, 0.55 GB
python3 -I climbs.py ../verbatim/.crafter/records25.html          # records + families, ~5 s
python3 -I check_479707247.py ../verbatim/.crafter/records25.html # the 49-bit climb
