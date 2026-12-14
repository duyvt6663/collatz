"""Referee: test the predecessor lower bound on actual integers.
Claim (W86): if u = r mod 3^l and every integer in u's restricted backward tree (steps t=1..2l at level l,
y=(2^t u-1)/3, recursing with l-1) is >= B, then u >= B*f_l(r)/F.  The claim is scale-free, so the strongest
form is u >= min(tree U {u}) * f_l(r)/F.  We test it exhaustively for small u and on random huge u,
using the rounded table f produced by the author's own prepare() (dump_tables)."""
import random, subprocess, sys
from fractions import Fraction as Fr
F = 2**30
tab = {}
for line in subprocess.run(["./dump_tables"], capture_output=True, text=True, check=True).stdout.split("\n"):
    if line:
        k, i, f = map(int, line.split()); tab[k, i] = f

def tree_min(u, l):
    """minimum over the restricted backward tree below u (not including u)"""
    best = None
    for t in range(1, 2*l + 1):
        z = (u << t) - 1
        if z % 3 == 0:
            y = z // 3
            assert y > 0 and y % 2 == 1
            # forward check: y reaches u in exactly t shortcut steps
            v = (3*y + 1) // 2
            for _ in range(t - 1): v //= 2
            assert v == u
            m = y
            sub = tree_min(y, l - 1)
            if sub is not None: m = min(m, sub)
            best = m if best is None else min(best, m)
    return best

bad = 0; checked = 0; tight = []
for l in range(0, 6):
    for u in range(1, 60001):
        m = tree_min(u, l)
        low = u if m is None else min(u, m)
        f = tab[l, u % 3**l]
        checked += 1
        if Fr(u) < Fr(low * f, F): bad += 1
        else: tight.append((Fr(u)/(Fr(low*f, F)), l, u))
print("exhaustive l=0..5, u=1..60000:", checked, "cases, violations:", bad)
random.seed(1)
bad8 = 0
for _ in range(60):
    u = random.randrange(2**70, 2**76)
    for l in (6, 7, 8):
        m = tree_min(u, l)
        low = u if m is None else min(u, m)
        if Fr(u) < Fr(low * tab[l, u % 3**l], F): bad8 += 1
print("random u in [2^70,2^76), l=6,7,8: 180 cases, violations:", bad8)
print("min slack ratio u/(min*f/F) over exhaustive cases:", float(min(tight)[0]))
