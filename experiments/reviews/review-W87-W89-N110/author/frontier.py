"""Exact checks for the next pair. Run with assertions enabled."""
from functools import lru_cache
from horizon import B,F,P,Q,R,S,L,l,M,m

N,a=P+R,Q+S
assert (N,a)==(217976794617,137528045312)
D=N*L-a*m
H=25250<<60
theta=F(57,100)
rho=theta*B/H

@lru_cache(None)
def phase(j):
    x=F(2)**(-j)
    while x<1:x*=3
    while x>=3:x/=3
    return x

def loss(k):
    return 1-F(k,3*B)

def cap(k,cut):
    q=[phase(j) for j in range(k)]
    return max(sum(max(0,(p/t if t>=p else p/(3*t))/loss(k)-cut)
                   for t in q) for p in q)

def exceptional(k,r):
    bound=r/loss(k)
    assert bound<9
    return sum(2**sum(3*phase(j-t)<=bound for j in range(k+1) if j!=t)
               for t in range(k+1))

k=81
E=exceptional(k,4)
W=cap(k,0)
b=F(B,2**k)
assert E==251658240
assert k*b<W<F(498265,10000)
windows=(4*B*D-b*N-E-k)//(W-k*b)+1
assert windows==163471926
assert (2**81)*3**30 < B*2**60*loss(60)
print('exceptions, disjoint windows',E,windows)

assert 3**8<2**13
V=cap(232,theta)
cost=1-rho+B*V/H
assert V<F(237877,10000) and cost<F(2908,1000)
minimum=(3*B*D-rho*a-232)//cost+1
assert minimum==2598732
print('distinct witnesses',minimum)

p,q=1193652440098,753110839881
assert N*q-a*p==1 and p*l-q*M<0<D
assert 3*H*D-theta*a-220>91962283
assert 3*H*L/a>220
assert N+p==1411629234715
print('conditional strict upper endpoint',N+p)
