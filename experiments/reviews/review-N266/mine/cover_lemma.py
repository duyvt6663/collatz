"""Checks of the two combinatorial steps in N266 sec. 3.
(a) An inclusion-minimal subfamily covering a union of intervals has no point in three members,
    so with all lengths >= L inside a window of length m it has at most 2m/L + 2 members.
(b) Factor count: for a word w and a family of retained intervals,
    p_w(k) <= #(starts outside the union) + sum_I p_I(k) + k * #(intervals)
    (here tested on real 3x+1 words with the band intervals through covered dates).
"""
import sys, os, random, math
sys.path.insert(0, os.path.dirname(__file__))
from common import Band, heights, orbit

rng = random.Random(1)
def minimal_cover(iv):
    iv = sorted(set(iv))
    keep = list(iv)
    changed = True
    while changed:
        changed = False
        for x in list(keep):
            rest = [y for y in keep if y != x]
            pts = set(p for a, b in rest for p in range(a, b + 1))
            if all(p in pts for p in range(x[0], x[1] + 1)):
                keep = rest; changed = True; break
    return keep
worst_ply = 0; worst_ratio = 0
for trial in range(300):
    m = rng.randrange(50, 200); L = rng.randrange(3, 30)
    iv = []
    for _ in range(rng.randrange(5, 60)):
        a = rng.randrange(0, m - L); b = min(m, a + L + rng.randrange(0, 2 * L))
        iv.append((a, b))
    keep = minimal_cover(iv)
    ply = max(sum(a <= p <= b for a, b in keep) for p in range(m + 1))
    worst_ply = max(worst_ply, ply)
    worst_ratio = max(worst_ratio, len(keep) / (2 * m / L + 2))
print('(a) 300 random families: max ply of a minimal subcover = %d (claim <= 2); max #members / (2m/L+2) = %.3f (claim <= 1)' % (worst_ply, worst_ratio))

def factors(w, k): return {w[i:i+k] for i in range(len(w) - k + 1)}
viol = 0; tests = 0; slack = []
for x in [2**60 - 1, 63728127, 2788008987, rng.getrandbits(200) | 1]:
    y = orbit(x, steps=400)
    B = Band(y, 3, 'closed'); n = len(y) - 1
    w = ''.join(str(v % 2) for v in y[:-1])
    # maximal feasible intervals
    iv = []; e = 0
    for s in range(n + 1):
        if e < s: e = s
        while e < n and B.feasible(s, e + 1): e += 1
        if e - s >= 8: iv.append((s, e))
    keep = minimal_cover(iv) if len(iv) < 400 else iv
    union = set(p for a, b in keep for p in range(a, b))      # bit positions inside some interval
    for k in (2, 4, 8, 16):
        tests += 1
        lhs = len(factors(w, k))
        starts_out = sum(1 for s in range(n - k + 1) if s not in union)
        inside = set()
        for a, b in keep: inside |= factors(w[a:b], k)
        rhs = starts_out + len(inside) + k * len(keep)
        slack.append(rhs - lhs)
        if lhs > rhs: viol += 1
print('(b) %d (word, k) cases: violations = %d; min slack = %d' % (tests, viol, min(slack)))
