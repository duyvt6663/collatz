"""Uncapped closure of the reverse graph up to the state A(11) (sign e).

Same rules as graph.py, but nothing is expanded beyond the state (d,z) = (1, 11e)
after deficit 2 was reached.  If this terminates, every route that returns to
deficit 0 after touching 2 must pass through A(11e) (proof of the forced chain
in N137, and of N136's necessity), with no cap on z and no depth bound.
"""
import sys
from collections import deque
for e in (1, -1):
    start = (1, e, 0, True, False)
    seen = {start}; q = deque([start]); returns = set(); stops = 0
    while q:
        s = q.popleft()
        d, z, zz, ones, hit = s
        if d == 0:
            returns.add((z, hit)); continue
        if (d, z) == (1, 11*e) and hit:
            stops += 1; continue
        for b in (0, 1):
            if b == 1 and zz >= 2: continue
            if b == 0 and zz == 2 and not ones: continue
            if b == 0 and zz == 3: continue
            for a in (0, 1):
                h = d + b - a
                if not 0 <= h <= 2: continue
                num = 2*z + e*3**d*b - e*a
                if num % 3**a: continue
                pz = num // 3**a
                if h > 0 and pz % 3 == 0: continue
                t = (h, pz, 0 if b else zz + 1, ones if b == 0 else (ones and zz == 0), hit or h == 2)
                if t not in seen: seen.add(t); q.append(t)
    print('e=%+d: closed with %d states, max |z| %d, returns %s, stops at A(%d): %d' % (
        e, len(seen), max(abs(s[1]) for s in seen), sorted(returns), 11*e, stops))
    print('   states:', sorted(((s[0], s[1]) for s in seen), key=lambda p: (p[0], abs(p[1]))))
