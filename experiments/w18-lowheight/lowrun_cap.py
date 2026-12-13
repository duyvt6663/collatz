"""Lemma B (low-run cap), computed exactly.
On the P/Q branch with M >= B, count starts i whose next n heights h_{i+1..i+n} (and h_i)
all lie in {0..H}. Same cells, box width W and stride argument as N13 section 3.
Bound = sum over cells, over admissible height paths, of 1 + floor(W / 2^(s+1)), s = f_n - H_end.
"""
import sys
from collections import defaultdict
from fractions import Fraction as F
from cycles import P, Q, UNIT

def lowrun_bound(n, Hmax):
    cuts = sorted({(-i*P) % Q for i in range(n+1)}) + [Q]
    total = 0; words = 0
    for z, w in zip(cuts, cuts[1:]):
        paths = {0: 1}
        turns = 0
        for i in range(1, n+1):
            prev = turns
            turns = (i*P + z)//Q
            inc = turns - prev
            nxt = defaultdict(int)
            for h, c in paths.items():
                for H in range(0, min(Hmax, h+inc-1)+1):   # a = h+inc-H >= 1
                    nxt[H] += c
            paths = nxt
        width = F(44247*UNIT*(7*(w-z)+50), 5*Q)
        for H, c in paths.items():
            total += c*(1 + width // 2**(turns-H+1))
            words += c
    return total, words

if __name__ == '__main__':
    for n in (20, 30, 44, 60, 80):
        for Hm in (0, 1, 2, 3):
            t, wd = lowrun_bound(n, Hm)
            print(f"n={n} Hmax={Hm} bound={t} words={wd} bound/Q={t/Q:.3e}", flush=True)
