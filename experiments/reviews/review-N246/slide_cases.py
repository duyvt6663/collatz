"""Independent check of N246 section 3 (sliding identities, case split, single resonance)
on real integer paths, for 3n+1 and the 3n-1 mirror.  Exact rational arithmetic.
sign=+1: odd y -> (3y+1)/2 ;  sign=-1: odd y -> (3y-1)/2 ; even y -> y/2.
For every date s and gap length l with w=y[s+l] odd, take v=y[s], slide (V_t,W_t)
through initial (0,1) pairs, classify the stop, and check:
  * r <= d = v2(v); 11 and 10 only at r=d; 00 only at r<d   (single resonance)
  * E_t = (3/2)^t (E+sign) - sign for t<=r ;  S_t = 3^t G
  * 11: E_j-E_i = sign-adjusted (3/2)^r G (R-2^r)/2 with R=(E+1)/G (mirror: R=(|E|+1)/G)
  * 00: E_j = E_i/2 ; 10: E_j = 3/4 E_i + sign/4 - sign S_i/2
  * same odd count b+i in both windows
In mirror coordinates E'=-E all formulas coincide with the 3n+1 ones (conjugation y->-y).
"""
from fractions import Fraction as F
import random

def step(y, sign):
    return (3*y+sign)//2 if y % 2 else y//2

def walk(y, n, sign):
    p = [y]
    for _ in range(n):
        p.append(step(p[-1], sign))
    return p

def win(p, i, h):
    b = sum(t % 2 for t in p[i:i+h])
    g = F(3**b, 2**h)
    return b, g, p[i+h] - g*p[i]

def v2(n):
    d = 0
    while n % 2 == 0:
        n //= 2; d += 1
    return d

def check(sign, starts, steps, lens):
    cases = {'00': 0, '10': 0, '11': 0}
    small11 = []          # resonance witnesses: case 11 with |E|>=10 but |diff|<1
    nwin = 0
    for x in starts:
        p = walk(x, steps, sign)
        if min(p) <= 0:
            continue
        for l in lens:
            for s in range(0, steps - 2*l):
                if p[s+l] % 2 == 0 or p[s] == 0:
                    continue
                b, G, E = win(p, s, l)
                Ep = sign*E                     # E' = -E for the mirror
                d = v2(p[s])
                r = 0
                while (p[s+r] % 2, p[s+l+r] % 2) == (0, 1):
                    r += 1
                key = f"{p[s+r]%2}{p[s+l+r]%2}"
                assert r <= d
                assert (key == '00') == (r < d)
                cases[key] += 1
                for t in range(r+1):
                    bt, St, Et = win(p, s+t, l)
                    assert St == 3**t*G and bt == b+t
                    assert sign*Et == F(3, 2)**t*(Ep+1) - 1
                i = r - (key == '10'); j = r + 1
                assert i >= 0
                bi, Si, Ei = win(p, s+i, l); bj, Sj, Ej = win(p, s+j, l)
                assert bi == bj == b+i and Si == Sj
                Ei, Ej = sign*Ei, sign*Ej
                if key == '11':
                    R = (Ep+1)/G
                    assert Ej - Ei == F(3, 2)**r*G*(R - 2**r)/2
                    if Ep >= 10 and abs(Ej-Ei) < 1:
                        small11.append((x, s, l, float(Ep), float(Ej-Ei), r, float(R)))
                elif key == '00':
                    assert Ej == Ei/2
                else:
                    assert Ej == F(3, 4)*Ei + F(1, 4) - Si/2
                    assert abs(Ej-Ei) >= Ei/4 - F(1, 4)
                nwin += 1
    return nwin, cases, small11

random.seed(246)
for sign, name in ((1, '3n+1'), (-1, '3n-1')):
    starts = [random.getrandbits(64) | 1 for _ in range(40)] + list(range(3, 300, 2))
    nwin, cases, small = check(sign, starts, 120, (6, 12, 24, 40))
    print(name, 'windows', nwin, 'cases', cases, 'case-11 resonances (|E|>=10, |E_j-E_i|<1):', len(small))
    for w in small[:3]:
        print('   witness start=%d date=%d l=%d  E=%.3f  diff=%.4f  r=%d  R=%.4f' % w)
# mirror cycle 17 (shortcut period 11) and the cycle {5,7}
for x in (17, 5):
    nwin, cases, small = check(-1, [x], 200, (6, 11, 22))
    print('3n-1 cycle through', x, 'windows', nwin, 'cases', cases)
print('all identities hold')
