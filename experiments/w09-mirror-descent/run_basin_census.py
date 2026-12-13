#!/usr/bin/env python3
"""Basin-resolved census of the W06 binary/ternary filters.

Samples candidate starts uniformly from [2^71, 2^72), conditioned on being odd
and not divisible by 3 (the preconditions for W06's least-counterexample m).
For each sample:
  * basin of arrival under the shortcut map (3n+1: 1; 3n-1: 1, 5, or 17),
  * exact first forward-descent depth through depth 20,
  * exact first reverse-descent depth through depth 20 from the W06 ternary
    residue map (validated against a direct reverse-tree search in
    validate_filters.py).

Usage: python3 run_basin_census.py SAMPLES_PER_SIGN SEED
Writes out/w09-mirror-descent/basin_census.tsv and prints the same table.
"""
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mirror_common as mc  # noqa: E402

S = 20
M, REV_PLUS, REV_COUNTS, CROSS_WORDS = mc.reverse_depth_map(S, 1)
M_MINUS, REV_MINUS, _, _ = mc.reverse_depth_map(S, -1)
assert M == M_MINUS
assert all(REV_MINUS[r] == REV_PLUS[(-r) % M] for r in range(M)), "sign symmetry failed"


def wilson(k, n, z=1.959963984540054):
    if n == 0:
        return (0.0, 0.0)
    p = k / n
    den = 1 + z * z / n
    centre = (p + z * z / (2 * n)) / den
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return centre - half, centre + half


def sample_census(sign, wanted, rng):
    dmap = REV_MINUS if sign < 0 else REV_PLUS
    total = Counter()
    fsurv = Counter()
    rsurv = Counter()
    both = Counter()
    fd = defaultdict(Counter)
    rd = defaultdict(Counter)
    tried = 0
    while sum(total.values()) < wanted:
        tried += 1
        n = (1 << 71) | rng.getrandbits(71)
        if n % 2 == 0 or n % 3 == 0:
            continue
        b = mc.basin(n, sign)
        if b is None:
            raise RuntimeError("unresolved basin")
        total[b] += 1
        df = mc.forward_first_depth(n, sign, S)
        dr = dmap[n % M]
        fd[b][df] += 1
        rd[b][dr] += 1
        if df is None:
            fsurv[b] += 1
        if dr == 255:
            rsurv[b] += 1
        if df is None and dr == 255:
            both[b] += 1
    return total, fsurv, rsurv, both, fd, rd, tried


def main():
    wanted = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261213
    outdir = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")
    os.makedirs(outdir, exist_ok=True)
    rows = []
    start = time.time()
    for sign in (-1, 1):
        rng = random.Random(seed + (0 if sign < 0 else 1))
        total, fsurv, rsurv, both, fd, rd, tried = sample_census(sign, wanted, rng)
        for b in sorted(total):
            n = total[b]
            rows.append({
                "sign": sign,
                "basin": b,
                "total": n,
                "fwd_survivors": fsurv[b],
                "rev_survivors": rsurv[b],
                "both_survivors": both[b],
                "fwd_rate": fsurv[b] / n,
                "rev_rate": rsurv[b] / n,
                "both_rate": both[b] / n,
                "both_ci_low": wilson(both[b], n)[0],
                "both_ci_high": wilson(both[b], n)[1],
                "fd_hist": dict(sorted(fd[b].items(), key=lambda kv: (kv[0] is None, kv[0] or 0))),
                "rd_hist": dict(sorted(rd[b].items(), key=lambda kv: (kv[0] == 255, kv[0]))),
                "tried": tried,
            })
        print(f"sign {sign:+d}: {wanted} eligible samples in {time.time()-start:.1f}s cumulative, "
              f"tried {tried}")
        for row in [r for r in rows if r["sign"] == sign]:
            print("  basin {basin}: n={total} fwd={fwd_survivors} ({fwd_rate:.6%}) "
                  "rev={rev_survivors} ({rev_rate:.6%}) both={both_survivors} "
                  "({both_rate:.6%} [{both_ci_low:.6%},{both_ci_high:.6%}])".format(**row))

    path = os.path.join(outdir, "basin_census.tsv")
    with open(path, "w") as f:
        f.write("sign\tbasin\ttotal\tfwd_survivors\tfwd_rate\trev_survivors\trev_rate\t"
                "both_survivors\tboth_rate\tboth_ci_low\tboth_ci_high\tfwd_first_depth\trev_first_depth\n")
        for r in rows:
            f.write(f"{r['sign']:+d}\t{r['basin']}\t{r['total']}\t{r['fwd_survivors']}\t"
                    f"{r['fwd_rate']:.12f}\t{r['rev_survivors']}\t{r['rev_rate']:.12f}\t"
                    f"{r['both_survivors']}\t{r['both_rate']:.12f}\t{r['both_ci_low']:.12f}\t"
                    f"{r['both_ci_high']:.12f}\t{r['fd_hist']}\t{r['rd_hist']}\n")
    # Exact class-level comparison values, no sampling.
    fwd_first, fwd_alive = mc.forward_first_depth_by_word(S)
    fwd_rate_odd = fwd_alive / (2 ** (S - 1))
    rev_rate_coprime = REV_PLUS.count(255) / (M - M // 3)
    predicted = fwd_rate_odd * rev_rate_coprime
    exact_rev_hist = {d: REV_PLUS.count(d) for d in range(1, S + 1) if REV_PLUS.count(d)}
    exact_rev_hist[None] = REV_PLUS.count(255)
    exact_fwd_hist = dict(fwd_first)
    exact_fwd_hist[None] = fwd_alive
    meta = [
        f"samples_per_sign={wanted}",
        f"seed={seed}",
        f"window=[2^71,2^72), conditioned odd and 3 not dividing n",
        f"binary_survivor_classes={fwd_alive}/2^{S}",
        f"binary_survivor_rate_among_odd={fwd_rate_odd:.12f}",
        f"ternary_survivor_classes={REV_PLUS.count(255)}/3^14",
        f"ternary_survivor_rate_among_coprime={rev_rate_coprime:.12f}",
        f"CRT_product_among_eligible={predicted:.12f}",
        f"forward_first_depth_class_counts={exact_fwd_hist}",
        f"reverse_first_depth_class_counts={exact_rev_hist}",
        f"reverse_crossing_word_counts_by_depth={REV_COUNTS}",
        f"reverse_crossing_words={CROSS_WORDS}",
        f"sign_negation_symmetry=exact",
    ]
    with open(os.path.join(outdir, "basin_census.log"), "w") as f:
        f.write("\n".join(meta) + "\n")
        for r in rows:
            f.write(repr(r) + "\n")
    print("\n".join(meta))
    print("wrote", path)


if __name__ == "__main__":
    main()
