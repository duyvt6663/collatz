"""Own check 2: W67's recurrence claim  9^r B >= min(8^n / R_n, lambda^n (R_n - 1)).
Exhaustive over all binary words of length n <= 10 with R_n >= 2 and all integer polynomials
of degree r < n with coefficients in {-1,0,1} (degree <= 5), plus products (8X-9)S with S in
{-1,0,1}^(<=3) and (X^s - 1)(X^t - 1) for the interleaving case.  Also reports how tight it is."""
import itertools, time
from fractions import Fraction
from own_core import residues

t0 = time.time()
lam = Fraction(9, 8)
def annihilates(c, e):
    r = len(c) - 1
    return all(sum(c[j] * e[i + j] for j in range(r + 1)) == 0 for i in range(len(e) - r))

def polymul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): out[i + j] += x * y
    return out

polys = []
for r in range(1, 6):
    for c in itertools.product((-1, 0, 1), repeat=r + 1):
        if c[-1] != 0: polys.append(list(c))
for r in range(0, 4):
    for s in itertools.product((-1, 0, 1), repeat=r + 1):
        if s[-1] != 0: polys.append(polymul([-9, 8], list(s)))
for s in range(1, 5):
    for t in range(1, 5):
        polys.append(polymul([-1] + [0] * (s - 1) + [1], [-1] + [0] * (t - 1) + [1]))
checked = 0; tight = None; via_root = 0
for n in range(2, 11):
    for e in itertools.product((0, 1), repeat=n):
        R = residues(e)
        if R < 2: continue
        for c in polys:
            r = len(c) - 1
            if r >= n or not annihilates(c, e): continue
            B = sum(abs(x) for x in c)
            lhs = 9 ** r * B
            rhs = min(Fraction(8 ** n, R), lam ** n * (R - 1))
            assert lhs >= rhs, (e, c)
            checked += 1
            P = sum(Fraction(x) * lam ** j for j, x in enumerate(c))
            if P == 0: via_root += 1
            ratio = float(rhs / lhs)
            if tight is None or ratio > tight[0]: tight = (ratio, e, c)
print('annihilating (word, polynomial) pairs checked:', checked, ' with P(9/8) = 0:', via_root)
print('largest min(...)/(9^r B):', round(tight[0], 4), 'at word', ''.join(map(str, tight[1])), 'P coefficients', tight[2])
print('time %.1fs' % (time.time() - t0))
