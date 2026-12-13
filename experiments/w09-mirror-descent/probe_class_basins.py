#!/usr/bin/env python3
"""Probe whether surviving W06 residue classes are basin-pure under 3n-1.

For each category -- binary-only, ternary-only, combined -- sample residue
classes that survive the depth-20 W06 filter.  For each class take several
independent large representatives > 2^71 in the same class, all odd and not
divisible by 3, and classify their 3n-1 basin (1, 5, or 17).  If a class
routinely contains more than one basin, the filter class by itself does not
identify an endpoint.

Usage: python3 probe_class_basins.py CLASSES REPS SEED
Writes out/w09-mirror-descent/class_basin_probe.tsv.
"""
import math
import os
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mirror_common as mc  # noqa: E402

S = 20
M2 = 2 ** S
M, REV_MINUS, _, _ = mc.reverse_depth_map(S, -1)
MOD = M2 * M
# n = r + MOD*t with t >= TLO has n > 2^71.
TLO = ((1 << 71) + MOD - 1) // MOD
assert TLO * MOD >= (1 << 71)


def forward_class_ok(a, rng):
    """Binary-class survival, tested on a representative > 2^71."""
    t = TLO + rng.getrandbits(40)
    n = a + M2 * t
    return mc.forward_first_depth(n, -1, S) is None


def combine_crt(a, b):
    # n == a (mod 2^S), n == b (mod 3^14)
    inv = pow(M2, -1, M)
    return (a + M2 * (((b - a) * inv) % M)) % MOD


def random_forward_class(rng):
    while True:
        a = rng.randrange(1, M2, 2)  # candidates are odd
        if forward_class_ok(a, rng):
            return a


def random_reverse_class(rng):
    while True:
        b = rng.randrange(1, M)
        if b % 3 and REV_MINUS[b] == 255:
            return b


def random_combined_class(rng):
    while True:
        a = rng.randrange(1, M2, 2)
        b = rng.randrange(1, M)
        if b % 3 and REV_MINUS[b] == 255 and forward_class_ok(a, rng):
            return combine_crt(a, b)


def reps_for_class(kind, r, rng, count):
    mod = M2 if kind == "binary" else M if kind == "ternary" else MOD
    tlo = ((1 << 71) + mod - 1) // mod
    thi = ((1 << 72) - 1) // mod
    out = []
    for _ in range(count):
        # W06 candidates are odd and not divisible by 3.  All reps here obey
        # both conditions, so mixed basins cannot be explained by ineligible reps.
        for _attempt in range(1000):
            n = r + mod * rng.randrange(tlo, thi + 1)
            if n % 2 == 1 and n % 3 != 0:
                break
        else:
            raise RuntimeError("could not draw an eligible representative")
        assert (1 << 71) <= n < (1 << 72)
        out.append(n)
    return out


def check_rep(kind, n):
    if kind in ("binary", "combined"):
        if mc.forward_first_depth(n, -1, S) is not None:
            return False
    if kind in ("ternary", "combined"):
        if REV_MINUS[n % M] != 255:
            return False
    return True


def main():
    classes = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    reps = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 20261213
    rng = random.Random(seed)
    outdir = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")
    os.makedirs(outdir, exist_ok=True)
    rows = []
    for kind in ("binary", "ternary", "combined"):
        data = []
        filter_mismatch = 0
        unknown = 0
        rep_basin_counts = Counter()
        for _ in range(classes):
            if kind == "binary":
                r = random_forward_class(rng)
            elif kind == "ternary":
                r = random_reverse_class(rng)
            else:
                r = random_combined_class(rng)
            basins = []
            for n in reps_for_class(kind, r, rng, reps):
                if not check_rep(kind, n):
                    filter_mismatch += 1
                b = mc.basin(n, -1)
                if b is None:
                    unknown += 1
                else:
                    basins.append(b)
                    rep_basin_counts[b] += 1
            distinct = len(set(basins))
            data.append((r, distinct, tuple(sorted(basins))))
        mixed = sum(1 for _, d, _ in data if d > 1)
        all_same = sum(1 for _, d, _ in data if d == 1)
        dist = Counter(d for _, d, _ in data)
        row = {
            "kind": kind,
            "classes": classes,
            "reps_per_class": reps,
            "eligible_reps": classes * reps,
            "mixed_classes": mixed,
            "all_same_class": all_same,
            "distinct_basin_hist": dict(sorted(dist.items())),
            "rep_basin_counts": dict(sorted(rep_basin_counts.items())),
            "filter_mismatch_reps": filter_mismatch,
            "unknown_reps": unknown,
        }
        rows.append(row)
        print(row)
    path = os.path.join(outdir, "class_basin_probe.tsv")
    with open(path, "w") as f:
        f.write("kind\tclasses\treps_per_class\teligible_reps\tmixed_classes\tall_same_classes\t"
                "distinct_basin_hist\trep_basin_counts\tfilter_mismatch_reps\tunknown_reps\n")
        for r in rows:
            f.write(f"{r['kind']}\t{r['classes']}\t{r['reps_per_class']}\t{r['eligible_reps']}\t"
                    f"{r['mixed_classes']}\t{r['all_same_class']}\t"
                    f"{r['distinct_basin_hist']}\t{r['rep_basin_counts']}\t"
                    f"{r['filter_mismatch_reps']}\t{r['unknown_reps']}\n")
    print("wrote", path)


if __name__ == "__main__":
    main()
