"""Exact controls for the complete families in families.md. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

assert __debug__


def step(x):
    return (3*x + 1 if x % 2 else x) // 2


def val2(x):
    return (x & -x).bit_length()-1


def family(g, j):
    return 2**j*g + (2**(j+j%2)-1)//3


@lru_cache(None)
def identify(x):
    assert x % 2
    choices = []
    for j in range(x.bit_length()):
        g = x >> j
        b = val2(g+1)
        if b and 3**b*((g+1) >> b) % 4 == 3 and family(g,j) == x:
            choices.append((g,j))
    assert len(choices) == 1
    return choices[0]


@lru_cache(None)
def label(x, age):
    a = 0
    for _ in range(age):
        a += x % 2
        x = step(x)
    return x,a


def transient(x):
    odds = []
    t = 0
    while x != 2:
        assert x > 2 and t < 512
        if x % 2:
            odds.append((t,x))
        t += 1
        x = step(x)
    return odds,t


def check_transients():
    counts = Counter()
    for v in range(3,4096,2):
        odds, finish = transient(v)
        roots = set()
        for n,(t,x) in enumerate(odds[:-3]):
            g,j = identify(x)
            assert g not in roots
            roots.add(g)
            # x Q_n = 2^(finish-t) * 2 / 3^(len(odds)-n).
            assert 3*2**(finish-t+1) >= 3**(len(odds)-n)*2**j*(3*g+2)
            counts['odd' if j%2 else ('even' if j else 'zero')] += 1
    assert len(counts) == 3
    print('Transient family checks by index', dict(counts))


def check_cutoffs():
    p,v,J,m = 495,639,88,5
    b = val2(p+1)
    entrance = transient(p)[1]
    odds, finish = transient(v)
    A = len(odds)
    assert finish == J-m and label(p,J) == (2,A)
    assert label(p,J-1)[0] != label(v,finish-1)[0]
    horizon = max(entrance,b+2)
    checks = cross = early = 0
    for K in (1,2,3,4,6):
        L = 2*K
        N = (J-horizon-1)//L
        assert A-N*K >= 4
        sites = []
        for n,(t,x) in enumerate(odds[:N*K+1]):
            k,i = divmod(n,K)
            shift = (3**i-1).bit_length()
            D = k*L+shift-t
            g,j = identify(x)
            sites.append((k,i,D,g,j))
        roots = [g for k,i,D,g,j in sites]
        opening = [label(p,i)[0] for i in range(min(b,K))]
        assert all(identify(y)==(y,0) for y in opening)
        assert len(set(roots+opening)) == len(roots)+len(opening)
        for first in range(N+1):
            date = J-first*L
            z,a = label(p,date)
            scale = Q(2**(date-m)*z,3**a)
            active = [s for s in sites if s[0] >= first]
            bottom = min(D-j for k,i,D,g,j in active)
            top = max(D for k,i,D,g,j in active)+2
            for H in range(bottom,top+1):
                U = int(Q(2)**H*scale)
                groups = {}
                old = Counter()
                new = Counter()
                used = set()

                def add(y,key):
                    assert y <= U and y not in used
                    used.add(y)
                    actual = label(y,512)
                    assert groups.setdefault(key,actual) == actual

                for h in range(bottom,H+1):
                    for k,i,D,g,j in active:
                        size = max(0,1+j+h-D)
                        if h < D:
                            early += size
                        for ell in range(size):
                            add(2**(size-1-ell)*family(g,ell),(i,h))
                        new[i,h] += size
                for i,g in enumerate(opening):
                    shift = (3**i-1).bit_length()
                    h0 = 0
                    while g*2**h0 <= U:
                        key = (i,m+shift-i+h0)
                        for ell in range(h0+1):
                            y = 2**(h0-ell)*family(g,ell)
                            if y <= U:
                                add(y,key)
                                old[key] += 1
                        h0 += 1
                pairs = 2*sum(s*new[key] for key,s in old.items())
                lower = sum(s*s for s in old.values())+sum(s*s for s in new.values())+pairs
                exact = sum(s*s for s in Counter(label(y,512) for y in used).values())
                assert lower <= exact and (K!=1 or lower==exact)
                cross += pairs
                checks += 1
    assert cross > 0 and early > 0
    print('Cutoffs',checks,'old/new cross orders',cross,'inputs at h<D_n',early)


if __name__ == '__main__':
    check_transients()
    check_cutoffs()
