"""Independent finite checks for parents.md. Python 3.10+, assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

assert __debug__


def step(x):
    return (3*x+1 if x%2 else x)//2


def next_odd(x):
    assert x%2
    y,age = step(x),1
    while not y%2:
        y,age = step(y),age+1
    return y,age


def representative(x):
    assert x%2
    while x%2:
        x = step(x)
    return x%4 == 2


def family(g,j):
    return 2**j*g + (2**(j+j%2)-1)//3


@lru_cache(None)
def root(x):
    # Recover the representative by descending along the family.
    assert x%2
    y,j = x,0
    while not representative(y):
        if y%4 == 3:
            y,j = y//2,j+1
        else:
            assert y%8 == 5
            y,j = y//4,j+2
    assert family(y,j) == x
    return y,j


@lru_cache(None)
def forward(g):
    x,t = next_odd(g)
    y,j = root(x)
    return y,t+j


def parents(g,budget):
    if budget>=1 and g%3==2:
        yield (2*g-1)//3,1
    for ell in range(budget-1):
        x = family(g,ell)
        if x%3 == 1:
            yield (4*x-1)//3,ell+2


def inverse(g,q,budget):
    if not q:
        if budget >= 0:
            yield g,0
        return
    for a,s in parents(g,budget-q+1):
        assert representative(a) and forward(a)==(g,s)
        assert 3*(3*a+2) <= 2**s*(3*g+2)
        for b,r in inverse(a,q-1,budget-s):
            yield b,r+s


@lru_cache(None)
def label(x,age=512):
    a = 0
    for _ in range(age):
        a += x%2
        x = step(x)
    return x,a


def table():
    count = 0
    for a in range(1,65536,2):
        if not representative(a):
            continue
        g,s = forward(a)
        assert list(parents(g,s)).count((a,s)) == 1
        assert 3*(3*a+2) <= 2**s*(3*g+2)
        count += 1
    print('Parent table forward checks',count)


def cutoffs():
    p,v,J,m = 495,639,88,5
    z,A = label(p,J)
    assert (z,A) == label(v,J-m)
    assert label(p,J-1)[0] != label(v,J-m-1)[0]
    entrance = next(i for i in range(J) if label(p,i)[0]<=2)
    b = next(i for i in range(J) if label(p,i)[0]%2==0)
    old = [label(p,i)[0] for i in range(b)]
    assert all(representative(y) for y in old)
    roots,ages,indices = [],[],[]
    y,t = v,0
    for n in range(A):
        g,j = root(y)
        roots.append(g)
        indices.append(j)
        ages.append(t)
        if n:
            assert forward(roots[n-1]) == (g,t-ages[n-1]+j-indices[n-1])
        y,r = next_odd(y)
        t += r
    assert len(set(roots[:-2]))==A-2
    totals = Counter()
    for K in (1,3,6):
        # Grouping K turns of the cycle of one only tests sufficiency.
        L = 2*K
        N = (J-max(entrance,b+2)-1)//L
        assert A-N*K-3>=4
        opening = old[:K]
        for first in (0,N//2,N):
            date = J-first*L
            z,a = label(p,date)
            scale = Q(2**(date-m)*z,3**a)
            active = []
            for n in range(first*K,N*K+1):
                k,i = divmod(n,K)
                D = k*L+(3**i-1).bit_length()-ages[n]
                active.append((n,i,D))
            bottom = min(D-indices[n] for n,i,D in active)
            top = max(D for n,i,D in active)+1
            for H in range(bottom,top+1):
                U = int(Q(2)**H*scale)
                old_inputs = {}
                for i,g in enumerate(opening):
                    h0 = 0
                    while 2**h0*g<=U:
                        key = (i,m+(3**i-1).bit_length()-i+h0)
                        for j in range(h0+1):
                            y = 2**(h0-j)*family(g,j)
                            if y<=U:
                                assert y not in old_inputs
                                old_inputs[y] = key
                        h0 += 1
                prior = {}
                for q in range(5):
                    current = {}
                    targets = set()
                    for n,i,D in active:
                        end = n+q
                        g = roots[end]
                        assert g not in targets
                        targets.add(g)
                        offset = D-(ages[end]-ages[n])-indices[end]
                        for a,s in inverse(g,q,H-offset):
                            if a in opening:
                                continue
                            for h in range(offset+s,H+1):
                                w = h-offset-s
                                for j in range(w+1):
                                    y = 2**(w-j)*family(a,j)
                                    assert y<=U and y not in old_inputs and y not in current
                                    current[y] = (i,h)
                    assert prior.items()<=current.items()
                    prior = current
                    labels = {}
                    for pool in (current,old_inputs):
                        for y,key in pool.items():
                            pair = label(y)
                            assert labels.setdefault(key,pair)==pair
                    old_count = Counter(old_inputs.values())
                    new_count = Counter(current.values())
                    cross = 2*sum(c*new_count[k] for k,c in old_count.items())
                    lower = sum(c*c for c in (new_count+old_count).values())
                    actual = Counter(label(y) for pool in (current,old_inputs) for y in pool)
                    exact = sum(c*c for c in actual.values())
                    assert exact>=lower and (K!=1 or exact==lower)
                    totals[q,'tests'] += 1
                    totals[q,'inputs'] += len(current)
                    totals[q,'cross'] += cross
    for q in range(5):
        assert totals[q,'cross']>0
        assert totals[q,'inputs'] > totals[q-1,'inputs']
        print('Depth',q,'cutoffs',totals[q,'tests'],'new inputs',totals[q,'inputs'],
              'cross orders',totals[q,'cross'])


if __name__=='__main__':
    table()
    cutoffs()
