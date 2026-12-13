#!/usr/bin/env python3
"""Exhaustive basin probe over all W06 binary survivor classes.

The binary filter at depth 20 has exactly 27,328 surviving odd residue classes
mod 2^20.  This script enumerates all of them and, for each, draws REPS large
eligible representatives (>2^71, odd, not divisible by 3) in the same class.
It then records how many distinct 3n-1 basins (1, 5, 17) appear.

Usage: python3 exhaustive_binary_probe.py REPS SEED
Writes out/w09-mirror-descent/exhaustive_binary_probe.tsv.
"""
import json
import os
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mirror_common as mc  # noqa: E402

S = 20
M2 = 1 << S
reps = int(sys.argv[1]) if len(sys.argv) > 1 else 12
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261213
rng = random.Random(seed)
outdir = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")
os.makedirs(outdir, exist_ok=True)

# Enumerate actual forward-filter survivor classes for the 3n-1 map.
survivors = []
for a in range(1, M2, 2):
    n = (1 << 71) + a
    if mc.forward_first_depth(n, -1, S) is None:
        survivors.append(a)
assert len(survivors) == 27328, len(survivors)

tlo = ((1 << 71) + M2 - 1) // M2
thi = ((1 << 72) - 1) // M2
mixed = 0
all_same = 0
distinct_hist = Counter()
rep_basin_counts = Counter()
filter_mismatch = 0
unknown = 0
min_distinct = 3
for a in survivors:
    basins = set()
    for _ in range(reps):
        for _attempt in range(1000):
            n = a + M2 * rng.randrange(tlo, thi + 1)
            if n % 2 == 1 and n % 3 != 0:
                break
        else:
            raise RuntimeError("could not draw eligible representative")
        assert (1 << 71) <= n < (1 << 72)
        if mc.forward_first_depth(n, -1, S) is not None:
            filter_mismatch += 1
        b = mc.basin(n, -1)
        if b is None:
            unknown += 1
        else:
            basins.add(b)
            rep_basin_counts[b] += 1
    d = len(basins)
    min_distinct = min(min_distinct, d)
    distinct_hist[d] += 1
    if d > 1:
        mixed += 1
    else:
        all_same += 1

row = {
    "binary_survivor_classes": len(survivors),
    "reps_per_class": reps,
    "eligible_reps": len(survivors) * reps,
    "mixed_classes": mixed,
    "all_same_classes": all_same,
    "min_distinct_basins_per_class": min_distinct,
    "distinct_basin_hist": dict(sorted(distinct_hist.items())),
    "rep_basin_counts": dict(sorted(rep_basin_counts.items())),
    "filter_mismatch_reps": filter_mismatch,
    "unknown_reps": unknown,
    "seed": seed,
}
path = os.path.join(outdir, "exhaustive_binary_probe.tsv")
with open(path, "w") as f:
    f.write("binary_survivor_classes\treps_per_class\teligible_reps\tmixed_classes\t"
            "all_same_classes\tmin_distinct_basins_per_class\tdistinct_basin_hist\t"
            "rep_basin_counts\tfilter_mismatch_reps\tunknown_reps\tseed\n")
    f.write(f"{row['binary_survivor_classes']}\t{row['reps_per_class']}\t{row['eligible_reps']}\t"
            f"{row['mixed_classes']}\t{row['all_same_classes']}\t"
            f"{row['min_distinct_basins_per_class']}\t{row['distinct_basin_hist']}\t"
            f"{row['rep_basin_counts']}\t{row['filter_mismatch_reps']}\t"
            f"{row['unknown_reps']}\t{row['seed']}\n")
print(json.dumps(row, sort_keys=True))
print("wrote", path)
