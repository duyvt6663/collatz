#!/usr/bin/env python3
"""Write compact class-level tables for the W09 filters.

The tables are in out/w09-mirror-descent/:
  filter_depth_classes.tsv  - exact first-descent class counts for both filters
  expected_rates.txt        - exact no-correlation reference rates
"""
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mirror_common as mc  # noqa: E402

S = 20
outdir = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")
os.makedirs(outdir, exist_ok=True)
# Binary filter: exact map on odd residue classes for each sign.  The two
# signs have identical counts by depth but disjoint class sets.
fwd_counts = {}
for sign in (1, -1):
    _, _, fwd_counts[sign] = mc.forward_depth_map(S, sign)
assert fwd_counts[1] == fwd_counts[-1]
fwd_alive = fwd_counts[1][None]
_, dep, rev_crossing, words = mc.reverse_depth_map(S, -1)
M = len(dep)

with open(os.path.join(outdir, "filter_depth_classes.tsv"), "w") as f:
    f.write("filter\tsign\tfirst_descent_depth\tclass_count\tmodulus\tfraction\n")
    for sign, sign_label in ((1, "+1"), (-1, "-1")):
        for d, c in fwd_counts[sign].items():
            label = "alive" if d is None else str(d)
            denom = 2 ** (S - 1)  # odd candidate classes only
            f.write(f"binary\t{sign_label}\t{label}\t{c}\t{denom}\t{c/denom:.15f}\n")
    f.write(f"ternary\t+1\talive\t{dep.count(255)}\t{M}\t{dep.count(255)/M:.15f}\n")
    f.write(f"ternary\t+1\tineligible_multiple_of_3\t{dep.count(0)}\t{M}\t{dep.count(0)/M:.15f}\n")
    for d in range(1, S + 1):
        c = dep.count(d)
        if c:
            f.write(f"ternary\t+1\t{d}\t{c}\t{M}\t{c/M:.15f}\n")
    # 3n-1 is the exact negation of the 3n+1 map.
    f.write(f"ternary\t-1\talive\t{dep.count(255)}\t{M}\t{dep.count(255)/M:.15f}\n")
    f.write(f"ternary\t-1\tineligible_multiple_of_3\t{dep.count(0)}\t{M}\t{dep.count(0)/M:.15f}\n")
    for d in range(1, S + 1):
        c = dep.count(d)
        if c:
            f.write(f"ternary\t-1\t{d}\t{c}\t{M}\t{c/M:.15f}\n")

fwd_odd_den = 2 ** (S - 1)
rev_elig_den = M - M // 3
fwd_odd = {d: c for d, c in fwd_counts[1].items()}
rev_elig = {d: dep.count(d) for d in range(1, S + 1) if dep.count(d)}
rev_elig[None] = dep.count(255)
p_fwd = {d: Fraction(c, fwd_odd_den) for d, c in fwd_odd.items()}
p_rev = {d: Fraction(c, rev_elig_den) for d, c in rev_elig.items()}
p_both = p_fwd[None] * p_rev[None]
with open(os.path.join(outdir, "expected_rates.txt"), "w") as f:
    f.write(f"binary_survivors_odd_class_plus={fwd_alive}/{fwd_odd_den} = {fwd_alive/fwd_odd_den:.15f}\n")
    f.write(f"binary_survivors_odd_class_minus={fwd_alive}/{fwd_odd_den} = {fwd_alive/fwd_odd_den:.15f}\n")
    f.write(f"binary_survivors_if_even_classes_included={fwd_alive}/{2**S} = {fwd_alive/2**S:.15f}\n")
    f.write(f"ternary_survivors_all_classes={dep.count(255)}/{M} = {dep.count(255)/M:.15f}\n")
    f.write(f"ternary_survivors_among_coprime3={dep.count(255)}/{rev_elig_den} = {dep.count(255)/rev_elig_den:.15f}\n")
    f.write(f"combined_expected_among_eligible_odd_coprime3={p_both} = {float(p_both):.15f}\n")
    f.write(f"binary_first_depth_odds_sign+1={dict(sorted(fwd_counts[1].items(), key=lambda kv:(kv[0] is None, kv[0] or 0)))}\n")
    f.write(f"binary_first_depth_odds_sign-1={dict(sorted(fwd_counts[-1].items(), key=lambda kv:(kv[0] is None, kv[0] or 0)))}\n")
    f.write("binary_depth_counts_identical_across_signs=yes\n")
    f.write("binary_depth_class_sets_identical_across_signs=no (intersection 0 at every depth; see forward_class_set_comparison.tsv)\n")
    f.write(f"reverse_first_depth_eligible={dict(sorted(rev_elig.items(), key=lambda kv:(kv[0] is None, kv[0] or 0)))}\n")
    f.write(f"reverse_crossing_words_by_depth={rev_crossing}\n")
    f.write(f"total_crossing_words={words}\n")
    f.write(f"binary_depth20_residues={2**S}\n")
    f.write(f"ternary_depth20_modulus={M}\n")
# Exact residue map as raw bytes: one byte per class modulo 3^14.
# Codes: 0 = ineligible (3 | m), 1..20 = first reverse descent depth,
# 255 = no reverse descent through depth 20.
for sign, name in ((1, "plus"), (-1, "minus")):
    M, dep, _, _ = mc.reverse_depth_map(S, sign)
    assert len(dep) == M and M == 3 ** 14
    path = os.path.join(outdir, f"reverse_depth_map_{name}.bin")
    with open(path, "wb") as f:
        f.write(bytes(dep))
    print("wrote", path, len(dep), "bytes")

readme = f"""Exact W06 ternary (reverse) residue maps, depth {S}.

Files:
  reverse_depth_map_plus.bin   sign +1 (3n+1 map)
  reverse_depth_map_minus.bin  sign -1 (3n-1 map)

Format: one byte per residue class r = 0 .. {M - 1}, r = n mod 3^14.
  byte 0     : class is ineligible because n is a multiple of 3
  byte 1..20 : first reverse descent depth for that class
  byte 255   : no reverse descent through depth {S} (the W06 survivor)
No header; file length is exactly {M} bytes.

For the 3n-1 map, reverse_depth_map_minus[r] equals
reverse_depth_map_plus[(-r) mod {M}] for every r (checked by
validate_filters.py at depths 8, 12, 16, 20).  Counts are in
filter_depth_classes.tsv.  These maps are class-level only: a residue
class does not determine a 3n-1 basin, as class_basin_probe.tsv shows.
"""
with open(os.path.join(outdir, "reverse_depth_map_README.txt"), "w") as f:
    f.write(readme)

print(open(os.path.join(outdir, "expected_rates.txt")).read())
