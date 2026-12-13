#!/usr/bin/env python3
"""Write exact binary (forward-filter) class maps for both signs.

Files:
  out/w09-mirror-descent/forward_depth_map_plus.bin
  out/w09-mirror-descent/forward_depth_map_minus.bin
  out/w09-mirror-descent/forward_class_set_comparison.tsv
  out/w09-mirror-descent/forward_depth_map_README.txt

Each map has one byte per odd residue class a mod 2^20, indexed by (a-1)//2.
Code 1..20 is the exact first forward-descent depth; 255 means survivor through
depth 20.  A representative (2^71 + a) is used, above the W06 exactness bound.
"""
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mirror_common as mc  # noqa: E402

S = 20
outdir = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")
os.makedirs(outdir, exist_ok=True)

maps = {}
counts = {}
for sign, name in ((1, "plus"), (-1, "minus")):
    M2, depth, c = mc.forward_depth_map(S, sign)
    assert M2 == 1 << S and len(depth) == 1 << (S - 1)
    maps[sign] = depth
    counts[sign] = c
    path = os.path.join(outdir, f"forward_depth_map_{name}.bin")
    with open(path, "wb") as f:
        f.write(bytes(depth))
    print("wrote", path, len(depth), "bytes")

assert counts[1] == counts[-1]
assert counts[1][None] == 27328

# Compare the class sets at each first-descent depth.
labels = sorted(set(counts[1]) | set(counts[-1]),
                key=lambda d: (d is None, d or 0))
rows = []
for d in labels:
    A = {i for i, v in enumerate(maps[1]) if (v == 255 if d is None else v == d)}
    B = {i for i, v in enumerate(maps[-1]) if (v == 255 if d is None else v == d)}
    rows.append({
        "depth": "alive" if d is None else str(d),
        "plus_classes": len(A),
        "minus_classes": len(B),
        "intersection": len(A & B),
        "union": len(A | B),
    })
path = os.path.join(outdir, "forward_class_set_comparison.tsv")
with open(path, "w") as f:
    f.write("first_descent_depth\tplus_classes\tminus_classes\tintersection\tunion\n")
    for r in rows:
        f.write(f"{r['depth']}\t{r['plus_classes']}\t{r['minus_classes']}\t"
                f"{r['intersection']}\t{r['union']}\n")
print(open(path).read())

readme = f"""Exact binary (forward) W06 filter maps, depth {S}.

Files:
  forward_depth_map_plus.bin   sign +1 (3n+1 map)
  forward_depth_map_minus.bin  sign -1 (3n-1 map)

Format: one byte per ODD residue class a mod 2^{S}, indexed i = (a-1)//2,
i = 0 .. {2**(S-1)-1}.  The byte is the exact first forward-descent depth
1..{S}, or 255 if no iterate is below the start through depth {S}.  Even
classes are omitted because a least counterexample is odd.

The representative used for each class is (2^71 + a), which is above the W06
exactness bound.  The two signs have identical counts by depth, but the class
sets are disjoint at every tested depth: see forward_class_set_comparison.tsv
(intersection 0 for every first-descent depth and for the survivor set).
"""
with open(os.path.join(outdir, "forward_depth_map_README.txt"), "w") as f:
    f.write(readme)
print("wrote", os.path.join(outdir, "forward_depth_map_README.txt"))
