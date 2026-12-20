"""Exhaustive replay of N2442 section 1 in the logarithm-free form proved in Lean.
For every start x < 2^b and every record date L <= Lmax with odd count k:
  window n: 2^n 2^L <= 3^k 2^b < 2 2^n 2^L  (exists iff H = 2^L/3^k <= 2^b; unique)
  the start FAILS at (L,k) for the parameter u when some prefix 1 <= l <= n of the next n parities has
  (2 dc - l)^2 >= 4 u n.
Checks, for several u:
  (a) per (L,k): #fail <= (D+1) (k//3 + 4) |B(n,a)|   with D = k 2^L // (3 3^k), a^2 = 4 u n   [chain of the proof]
  (b) per (L,k): #fail * exp(2u) <= 2 n (L+4)(L+1) 2^b                                       [Lean theorem]
  (c) total:     #(fail at some record) * exp(2u) <= 2 b (Lmax+1)^3 (Lmax+4) 2^b              [Lean theorem]
  (d) every value at a record has z < 2 2^n + k//3 + 1 and n <= b.
"""
from math import exp
from collections import defaultdict
import sys
b=int(sys.argv[1]); Lmax=int(sys.argv[2]); us=[float(v) for v in sys.argv[3:]]
def T(y): return y//2 if y%2==0 else (3*y+1)//2
def window(L,k):
    A=3**k*2**b
    if 2**L>A: return None
    n=(A//2**L).bit_length()-1
    assert 2**n*2**L<=A<2*2**n*2**L
    return n
# bad residues B(n, thr): residues r<2^n with some prefix (2c-l)^2 >= thr ; store max over l of (2c-l)^2 per residue
maxdev_cache={}
def maxdev(n):
    if n not in maxdev_cache:
        arr=[0]*(1<<n)
        for r in range(1<<n):
            y=r; c=0; m=0
            for l in range(1,n+1):
                c+=y&1; y=T(y); d=(2*c-l)**2
                if d>m: m=d
            arr[r]=m
        maxdev_cache[n]=arr
    return maxdev_cache[n]
fail=defaultdict(lambda: [0]*len(us)); failany=[0]*len(us); nrec=0
for x in range(1<<b):
    y=x; k=0; ks=[0]; ys=[x]
    need=Lmax+b+1
    for i in range(need):
        k+=y&1; y=T(y); ks.append(k); ys.append(y)
    bestnum,bestden=1,1   # multiplier 3^k/2^L minimal so far (record = new min, ties allowed)
    any_=[False]*len(us)
    for L in range(Lmax+1):
        kL=ks[L]
        # record test: 3^kL / 2^L <= min over i<=L
        if 3**kL*bestden<=bestnum*2**L:
            bestnum,bestden=3**kL,2**L
            n=window(L,kL)
            if n is None: continue
            nrec+=1
            z=ys[L]
            assert n<=b and z<2*2**n+kL//3+1, (x,L)
            if n==0: continue
            m=0
            for l in range(1,n+1):
                d=(2*(ks[L+l]-kL)-l)**2
                if d>m: m=d
            assert m==maxdev(n)[z%(1<<n)]
            for j,u in enumerate(us):
                if m>=4*u*n:
                    fail[(L,kL,n)][j]+=1; any_[j]=True
    for j in range(len(us)):
        if any_[j]: failany[j]+=1
print(f'b={b} Lmax={Lmax}: {nrec} (start, record date) pairs with a window')
for j,u in enumerate(us):
    wa=wb=0.0
    for (L,k,n),cnt in fail.items():
        c=cnt[j]
        if c==0: continue
        D=k*2**L//(3*3**k)
        Bcard=sum(1 for v in maxdev(n) if v>=4*u*n)
        assert c<=(D+1)*(k//3+4)*Bcard, ('chain',L,k,n,c)
        bound=2*n*(L+4)*(L+1)*2**b*exp(-2*u)
        assert c<=bound, ('thm',L,k,n,c,bound)
        wa=max(wa,c/((D+1)*(k//3+4)*Bcard)); wb=max(wb,c/bound)
    tot=2*b*(Lmax+1)**3*(Lmax+4)*2**b*exp(-2*u)
    assert failany[j]<=tot
    print(f'  u={u}: starts failing at some record {failany[j]} of {2**b}; bound (c) {tot:.3e}; '
          f'largest ratio to chain bound (a) {wa:.4f}, to theorem bound (b) {wb:.2e}')
print('all assertions passed')
