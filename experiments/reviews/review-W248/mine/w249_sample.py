#!/usr/bin/env python3
"""Reproduce the width-599 sample of note #1457: twenty rows, Q=599 columns, in every column b1+b2=b3+b4 and
b5+b6=b7+b8 (rows 1-8 one-based), other rows free. Report plain rational rank (c=0 and c=1/2), weighted rank of
W249's M on all columns, and the longest repeated string in the row-by-row choice sequence."""
import sys, os, random, math
sys.path.insert(0, os.path.dirname(__file__))
P = (1 << 61) - 1
def rank_mod(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % P), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]; inv = pow(rows[rk][c], P - 2, P)
        rows[rk] = [x * inv % P for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % P:
                f = rows[i][c]; rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
        if rk == len(rows): break
    return rk
PAT = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1) if a + b == c + d]
assert len(PAT) == 6
def sample(Q, rnd):
    cols = []
    for k in range(Q):
        col = list(rnd.choice(PAT)) + list(rnd.choice(PAT)) + [rnd.randint(0, 1) for _ in range(12)]
        cols.append(col)
    return [[cols[k][j] for k in range(Q)] for j in range(20)]
def lrs(s):
    seen_ok = lambda L: len({s[i:i+L] for i in range(len(s) - L + 1)}) < len(s) - L + 1
    lo, hi = 0, len(s)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if seen_ok(mid): lo = mid
        else: hi = mid - 1
    return lo
if __name__ == "__main__":
    Q = 599; rnd = random.Random(1457); half = pow(2, P - 2, P)
    L = []; ranks0 = set(); ranksh = set()
    for t in range(200):
        B = sample(Q, rnd)
        s = "".join("".join(map(str, row)) for row in B)
        L.append(lrs(s))
        if t < 40:
            ranks0.add(rank_mod(B)); ranksh.add(rank_mod([[(x - half) % P for x in row] for row in B]))
    print("Q=599, 200 random arrays: plain rank (c=0) values", sorted(ranks0), "; centered c=1/2", sorted(ranksh), "(first 40)")
    print("longest repeated 0/1 string in the 11980-long row-by-row sequence: min %d, median %d, max %d; share with no repeat of length 28: %.2f" % (
        min(L), sorted(L)[100], max(L), sum(x < 28 for x in L) / len(L)))
    print("W249 sec 5 guaranteed length ceil(30 ln(20Q)) =", math.ceil(30 * math.log(20 * Q)))
    # weighted matrix M on all columns for 3 samples
    from w249_checks import tables
    from w249_phase import SIG
    Al, blk = tables(20 * Q)
    s = float(SIG)
    rnd = random.Random(1457)
    for t in range(3):
        B = sample(Q, rnd); rows = []
        for j in range(20):
            pj = math.floor(j * Q * s); row = []
            for k in range(Q):
                i = j * Q + k; e = pj + math.floor(k * s) - Al[i + 1]
                g = (blk[i][2] - blk[i][1]) % P
                v = g * pow(3, e, P) if e >= 0 else g * pow(pow(3, -e, P), P - 2, P)
                row.append(v * B[j][k] % P)
            rows.append(row)
        print("sample %d: plain rank %d, weighted M rank on all 599 columns %d" % (t, rank_mod(B), rank_mod(rows)))
