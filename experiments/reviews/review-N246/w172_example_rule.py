"""N246 section 5 uses shifts 0 and 2 on W172's pieces. Which shifts does N246's own
section-3 rule pick there, and what does a single constant cost on them?"""
from fractions import Fraction as F
def step(x): return (3*x+1)//2 if x % 2 else x//2
p = [4395]
for _ in range(40): p.append(step(p[-1]))
def meas(i, h):
    b = sum(t % 2 for t in p[i:i+h]); g = F(3**b, 2**h); return b, g, p[i+h]-g*p[i]
def v2(n):
    d = 0
    while n % 2 == 0: n //= 2; d += 1
    return d
rows = []
for s in (5, 24):
    v, w = p[s], p[s+6]
    r = 0
    while (p[s+r] % 2, p[s+6+r] % 2) == (0, 1): r += 1
    key = f"{p[s+r]%2}{p[s+6+r]%2}"
    i, j = r-(key == '10'), r+1
    bi, gi, ei = meas(s+i, 6); bj, gj, ej = meas(s+j, 6)
    b, G, E = meas(s, 6)
    print('v date', s, 'v', v, 'w', w, 'd=v2(v)', v2(v), 'stop', key, 'r', r, 'shifts', (i, j),
          'counts', (bi, bj), 'E_i*64', ei*64, 'E_j*64', ej*64, 'R=(E+1)/G', (E+1)/G)
    rows.append((ei, ej))
allv = [e for row in rows for e in row]
one = (max(allv)-min(allv))/2
two = max((max(r[k] for r in rows)-min(r[k] for r in rows))/2 for k in (0, 1))
print('single constant max error', one, float(one), '; per-shift constants max error', two, float(two))
