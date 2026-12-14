"""Referee: the W88 '12 steps suffice' lemma and the predecessor table of scale.cpp.
1. Recompute the table f_l(r) (Q = 2^26) from the W88 text with my own integer code; compare with scale.cpp's prepare().
2. For every level l <= 8 and residue r with f > Q, trace the maximising choices to the first baseline and record
   r moves, s steps: check 1 < f/Q <= 3^r/2^s and s <= 12 (the claim), and the largest s that occurs.
3. Integer test: for random huge u in every residue class mod 3^8, build the traced chain on the actual integer:
   each predecessor is a positive odd integer, T^s(y) = u exactly, s <= 12, and u >= y*f/Q (so y >= H forces u >= H f/Q)."""
import subprocess, random
from fractions import Fraction as F
Q = 1 << 26
dump = {}
for line in subprocess.run(["./dump_tables"], capture_output=True, text=True, check=True).stdout.split("\n"):
    if line:
        k, i, f = map(int, line.split()); dump[k, i] = f
f = {0: {0: Q}}
choice = {}
for l in range(1, 9):
    m = 3**l; f[l] = {}
    for r in range(m):
        best, arg = Q, None
        for t in range(1, 2*l + 1):
            if (r * 2**t) % 3 == 1:
                w = ((r * 2**t - 1)//3) % 3**(l-1)
                cand = (3 * f[l-1][w]) >> t
                if cand > best: best, arg = cand, (t, w)
        f[l][r] = best; choice[l, r] = arg
mism = sum(1 for (k, i), v in dump.items() if f[k][i] != v)
print("table entries", len(dump), "mismatches with scale.cpp prepare():", mism)
maxs = 0; hist = {}; bad = 0; nz = 0
def trace(l, r):
    moves = []
    while choice.get((l, r)) is not None:
        t, w = choice[l, r]; moves.append(t); l, r = l-1, w
    return moves
for l in range(1, 9):
    for r in range(3**l):
        if f[l][r] > Q:
            nz += 1
            mv = trace(l, r); rr, s = len(mv), sum(mv)
            if not (F(f[l][r], Q) <= F(3**rr, 2**s) and s <= 12 and rr <= l): bad += 1
            maxs = max(maxs, s); hist[s] = hist.get(s, 0) + 1
print("entries with f>Q:", nz, "violations of 1<f/Q<=3^r/2^s, s<=12:", bad, "largest s:", maxs, "histogram s->count:", dict(sorted(hist.items())))
print("max f/Q at level 8: %.6f  (W88 bound (3/2)^8 = %.6f)" % (max(f[8].values())/Q, 1.5**8))
random.seed(3)
T = lambda y: (3*y+1)//2 if y % 2 else y//2
ok = viol = 0
for r in range(3**8):
    if f[8][r] == Q: continue
    for _ in range(3):
        u = r + 3**8 * random.randrange(2**90, 2**91)
        y, s = u, 0
        for t in trace(8, r):
            z = (y << t) - 1
            assert z % 3 == 0
            y = z // 3; s += t
            assert y > 0 and y % 2 == 1
        v = y
        for _ in range(s): v = T(v)
        if v == u and s <= 12 and u * Q >= y * f[8][r]: ok += 1
        else: viol += 1
print("integer chains checked:", ok, "violations:", viol)
