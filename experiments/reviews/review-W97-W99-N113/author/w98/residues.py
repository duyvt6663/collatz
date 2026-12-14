"""Exact inverse Collatz counts for W96. Run with Python 3 and assertions enabled."""
from itertools import product
from math import gcd
N,A=217976794617,137528045312
assert gcd(N,A)==1

def residue(w):
    x=0
    m=1
    for t in reversed(w):
        m*=3
        x=(3*x+1)*pow(2,-t,m)%m
    return x

def route(x,k,budget):
    if k==0:return ()
    if x%3==0:return None
    for t in range(3-x%3,budget-k+2,2):
        y=((x<<t)-1)//3
        suffix=route(y,k-1,budget-t)
        if suffix is not None:return (t,)+suffix
    return None

def faster(w):
    z=route(residue(w),len(w),sum(w)-1)
    if z is not None:
        assert sum(z)<sum(w) and residue(w)==residue(z)
    return z

def factors(k):
    for r in sorted({(-i*N)%A for i in range(k+1)}):
        yield tuple(((i+1)*N+r)//A-(i*N+r)//A for i in range(k))

for k in range(1,17):
    bad=[]
    for w in product([1,2],repeat=k):
        z=faster(w)
        if z is not None: bad.append((w,z))
    if k<16:assert not bad
assert len(bad)==4
for w,z in bad:
    print(''.join(map(str,w)),z,residue(w),sum(w),sum(z),flush=True)
tested=0
for k in range(1,53):
    words=set(factors(k))
    assert len(words)==k+1
    for w in words:
        assert faster(w) is None
        tested+=1
print('critical factors without faster routes:',tested)
