"""Run the author's census (W104 seeds.py, unchanged, imported) at reduced limits for comparison
with w104_brute.c."""
import sys
sys.path.insert(0, sys.argv[1])
from seeds import census
for limit in map(int, sys.argv[2:]):
    counts, records = census(limit)
    print("limit", limit)
    for q in sorted(counts):
        if q: print(q, counts[q], records[q][0])
