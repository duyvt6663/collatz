"""Referee's brute-force test of the residue count on small windows (n = 5..10), row B's p/q.

For each phase cell, the size interval of starts is given directly (x0 in [lo*2^h0, hi*2^h0]), so the
test needs no phase theorem: it checks only the counting claim. Every odd x0 (no 3-filter) for every
start height h0 <= top is followed for n odd steps of 3x+1; the exact deficit sum of (T-c)_+ is compared
with the referee's ref_count and the author's count (same input, two formats). Both must be >= exact,
and they should agree with each other.
"""
import random, subprocess
from pathlib import Path
import ref_tables as rt
here = Path(__file__).resolve().parent
author_bin = here.parent / 'author/friends/cycle-gap/count'
R = rt.ROWS['B']; p, q = R['p'], R['q']
S = 4096; random.seed(7)
def step(x):
    y = 3 * x + 1; a = (y & -y).bit_length() - 1; return a, y >> a
grand = [0, 0, 0]
for n in range(5, 11):
    T = 560 * (n + 1); b = 920; slope = 700; top = (T - 1) // slope
    cuts = sorted({(-j * p) % q for j in range(n + 1)}) + [q]
    inv = [pow(3, -(j + 1), 1 << 128) for j in range(n)]
    mine = [f"{n} {T} {b} {slope} {top} {S} {len(cuts) - 1}"]
    auth = [n, T, b, slope, top, S]
    exact = []
    for z, w in zip(cuts, cuts[1:]):
        f = [(z + j * p) // q for j in range(n + 1)]
        fn = f[n]; d = fn + 1 - 40
        lo_ = (1 << (fn - 1)) + random.randrange(0, 50)
        hi_ = lo_ + random.randrange(1, min(400, 1 << (fn - 2)))
        unit = 1 << (-d)
        lo, hi = lo_ * unit, hi_ * unit
        prices = [[rt.price((z + j * p) % q + (w - z), q, h) for h in range(16)] for j in range(n + 1)]
        maxh = [top + f[j] - j for j in range(n + 1)]
        mine += [f"{z} {w} {lo} {hi}", ' '.join(map(str, f))] + [' '.join(map(str, c)) for c in prices]
        for j in range(n):
            vals = []
            for h in range(maxh[j] + 1):
                e = f[j] - h - d
                v = (inv[j] << e) if e >= 0 else (inv[j] >> (-e))
                vals.append(v & ((1 << 64) - 1))
            mine.append(' '.join(map(str, vals)))
        auth += [fn, lo, hi, w - z]
        for j in range(n + 1):
            auth += [f[j]] + prices[j]
        total = 0
        for h0 in range(top + 1):
            for x in range((lo_ << h0) | 1, (hi_ << h0) + 1, 2):
                y = x; H = h0; c = prices[0][min(h0, 15)] + min(T, slope * h0)
                for i in range(n):
                    a, y = step(y)
                    H += f[i + 1] - f[i] - a
                    if H < 0: break
                    c += prices[i + 1][min(H, 15)]
                else:
                    total += max(0, T - c + min(T, slope * H))
        exact.append(total)
    out_m = subprocess.run([str(here / 'ref_count')], input='\n'.join(mine) + '\n', text=True, capture_output=True, check=True).stdout
    up_m = [(int(r.split()[4]) << 64) + int(r.split()[5]) for r in out_m.splitlines()]
    out_a = subprocess.run([str(author_bin)], input=' '.join(map(str, auth)) + '\n', text=True, capture_output=True, check=True).stdout
    up_a = [int(r.split()[-1]) for r in out_a.splitlines()]
    assert len(up_m) == len(up_a) == len(exact) == n + 1
    assert all(e <= m for e, m in zip(exact, up_m)), 'referee counter undercounts'
    assert all(e <= a for e, a in zip(exact, up_a)), 'author counter undercounts'
    same = up_m == up_a
    print(f"n={n}: exact {sum(exact)}  referee upper {sum(up_m)}  author upper {sum(up_a)}  per-cell equal: {same}", flush=True)
    grand[0] += sum(exact); grand[1] += sum(up_m); grand[2] += sum(up_a)
print('totals', grand)
