#!/usr/bin/env python3
"""Exact checks for the W09 residue filters.

Checks:
  1. reverse_depth_map(S,+) and (S,-) are exact negations of one another;
  2. for random candidates > 2^71, the residue-map first reverse-descent depth
     equals a theory-free reverse-tree search, for both signs and several depths;
  3. the exact W06 depth-20 class counts (27,328 binary, 1,678,710 ternary)
     are reproduced, for both signs; the binary depth counts agree across signs
     while the binary class sets are disjoint at every depth;
  4. the three positive 3n-1 cycles are genuine shortcut cycles with minima
     1, 5 and 17.
Writes out/w09-mirror-descent/validation.txt.
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mirror_common as mc  # noqa: E402

outdir = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")
os.makedirs(outdir, exist_ok=True)
lines = []
checks_run = 0
checks_failed = 0


def check(cond, msg, verbose=True):
    """Record a check.  Random-comparison checks use verbose=False."""
    global checks_run, checks_failed
    checks_run += 1
    if not cond:
        checks_failed += 1
        lines.append("FAIL " + msg)
        raise SystemExit("FAILED: " + msg)
    if verbose:
        lines.append("PASS " + msg)


# 1. sign symmetry, per depth.
for S in mc.DEPTHS:
    Mp, dp, _, _ = mc.reverse_depth_map(S, 1)
    Mm, dm, _, _ = mc.reverse_depth_map(S, -1)
    check(Mp == Mm, f"depth {S}: same reverse modulus {Mp}")
    check(all(dm[r] == dp[(-r) % Mp] for r in range(Mp)),
          f"depth {S}: 3n-1 reverse depth map is exact negation of 3n+1")

# 2. Compare residue maps with direct reverse-tree search.
random.seed(20261213)
total_checked = 0
for S in (8, 12, 16, 20):
    for sign in (1, -1):
        M, dep, _, _ = mc.reverse_depth_map(S, sign)
        checked = 0
        for _ in range(400):
            n = (1 << 71) | random.getrandbits(71)
            if n % 3 == 0:
                continue
            got = mc.reverse_first_depth(n, sign, S)
            want = dep[n % M]
            want = 255 if want == 255 else want
            got_code = 255 if got is None else got
            check(got_code == want,
                  f"S={S} sign={sign:+d}: reverse-tree depth {got_code} == map {want}",
                  verbose=False)
            checked += 1
            total_checked += 1
        lines.append(f"INFO depth {S} sign {sign:+d}: {checked}/{checked} random exact-tree comparisons passed")

# 3. W06 class counts.
fwd_first, fwd_alive = mc.forward_first_depth_by_word(20)
check(fwd_alive == 27328, f"binary depth-20 survivors = {fwd_alive} (W06/reviewer B: 27328)")
check(sum(fwd_first.values()) + fwd_alive == 2 ** 20,
      "binary first-descent depths partition all 2^20 residue classes")
expected_odd = {d: c for d, c in fwd_first.items() if d != 1}
expected_odd[None] = fwd_alive
fwd_maps = {}
fwd_counts = {}
for sign in (1, -1):
    M2, fmap, fcounts = mc.forward_depth_map(20, sign)
    fwd_maps[sign] = fmap
    fwd_counts[sign] = fcounts
    check(M2 == 2 ** 20 and len(fmap) == 2 ** 19,
          f"sign {sign:+d}: binary map covers all 2^19 odd classes")
    check(fcounts == expected_odd,
          f"sign {sign:+d}: exact binary first-descent counts match W06 word counts")
    check(fcounts[None] == 27328,
          f"sign {sign:+d}: binary depth-20 survivors = {fcounts[None]} (W06/reviewer B: 27328)")
check(fwd_counts[1] == fwd_counts[-1],
      "binary first-descent depth counts are identical for sign +1 and -1")
for d in sorted(set(fwd_counts[1]) | set(fwd_counts[-1]),
                key=lambda x: (x is None, x or 0)):
    A = {i for i, v in enumerate(fwd_maps[1]) if (v == 255 if d is None else v == d)}
    B = {i for i, v in enumerate(fwd_maps[-1]) if (v == 255 if d is None else v == d)}
    check(len(A & B) == 0,
          f"binary sign +1/-1 class sets are disjoint at depth {d}")
for sign in (1, -1):
    M, dep, _, words = mc.reverse_depth_map(20, sign)
    alive = dep.count(255)
    killed = sum(dep.count(d) for d in range(1, 21))
    ineligible = dep.count(0)
    check(alive == 1678710, f"sign {sign:+d}: ternary depth-20 survivors = {alive} (reviewer B: 1678710)")
    check(alive + killed + ineligible == M,
          f"sign {sign:+d}: reverse depth map partitions {M} classes")
    check(words == 3331, f"sign {sign:+d}: first-crossing words = {words} (reviewer B: 3331)")
    lines.append(f"INFO sign {sign:+d}: reverse depth histogram " +
                 str({d: dep.count(d) for d in sorted(set(dep))}))

# 4. Known 3n-1 cycles.
cycles = {1: [1], 5: [5, 7, 10], 17: [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]}
for mn, cyc in cycles.items():
    check(min(cyc) == mn, f"3n-1 cycle has minimum {mn}")
    check(all(mc.U(cyc[i], -1) == cyc[(i + 1) % len(cyc)] for i in range(len(cyc))),
          f"3n-1 cycle through {mn} is genuine: {cyc}")

# 5. The known 3n-1 cycle minima themselves against the exact depth-20 filters.
lines.append("")
lines.append("CYCLE-MINIMA FILTER CHECK (direct exact iteration, depth 20)")
cycles_minus = {1: [1], 5: [5, 7, 10],
                17: [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]}
cycle_rows = []
for mn, cyc in sorted(cycles_minus.items()):
    fwd = mc.forward_first_depth(mn, -1, 20)
    rev = mc.reverse_first_depth(mn, -1, 20)
    fwd40 = mc.forward_first_depth(mn, -1, 40)
    rev40 = mc.reverse_first_depth(mn, -1, 40)
    check(fwd is None, f"3n-1 cycle minimum {mn}: no forward descent through depth 20")
    check(rev is None, f"3n-1 cycle minimum {mn}: no reverse descent through depth 20")
    check(fwd40 is None, f"3n-1 cycle minimum {mn}: no forward descent through depth 40")
    check(rev40 is None, f"3n-1 cycle minimum {mn}: no reverse descent through depth 40")
    cycle_rows.append(("3n-1", mn, len(cyc), fwd, rev, fwd40, rev40, "yes"))
    lines.append(f"INFO 3n-1 minimum {mn}: cycle length {len(cyc)}, "
                 f"forward d20={fwd} d40={fwd40}, reverse d20={rev} d40={rev40}")
# 3n+1 has only the known positive cycle 1.
fwd = mc.forward_first_depth(1, 1, 20)
rev = mc.reverse_first_depth(1, 1, 20)
fwd40 = mc.forward_first_depth(1, 1, 40)
rev40 = mc.reverse_first_depth(1, 1, 40)
check(fwd is None, "3n+1 cycle minimum 1: no forward descent through depth 20")
check(rev is None, "3n+1 cycle minimum 1: no reverse descent through depth 20")
check(fwd40 is None, "3n+1 cycle minimum 1: no forward descent through depth 40")
check(rev40 is None, "3n+1 cycle minimum 1: no reverse descent through depth 40")
cycle_rows.append(("3n+1", 1, 1, fwd, rev, fwd40, rev40, "yes"))
lines.append(f"INFO 3n+1 minimum 1: cycle length 1, "
             f"forward d20={fwd} d40={fwd40}, reverse d20={rev} d40={rev40}")
# 5 is the least positive integer whose 3n-1 orbit does not reach 1:
# 1..4 all do, and 5 is an exact 3-cycle.
for n in range(1, 5):
    check(mc.basin(n, -1) == 1, f"3n-1: {n} reaches basin 1")
check(mc.basin(5, -1) == 5, "3n-1: 5 is the least positive non-basin-1 start")
for mn, cyc in sorted(cycles_minus.items()):
    check(all(mc.U(cyc[i], -1) == cyc[(i + 1) % len(cyc)] for i in range(len(cyc))),
          f"3n-1: cycle through {mn} is exact")
with open(os.path.join(outdir, "cycle_minima_filters.tsv"), "w") as f:
    f.write("map\tcycle_min\tcycle_length\tfwd_first_depth20\t"
            "rev_first_depth20\tfwd_first_depth40\trev_first_depth40\tpasses_both\n")
    for row in cycle_rows:
        f.write("\t".join(map(str, row)) + "\n")

lines.append(f"INFO total random exact-tree comparisons = {total_checked}")
lines.append(f"INFO total checks run = {checks_run}, failed = {checks_failed}")
path = os.path.join(outdir, "validation.txt")
with open(path, "w") as f:
    f.write("\n".join(lines) + "\n")
print("\n".join(lines))
print("wrote", path)
