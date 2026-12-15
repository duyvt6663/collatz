#!/usr/bin/env python3
"""Illustration only (W248 is asymptotic, ineffective): for the longest small real examples of the opening
scenario, list the stretch constants C_j, the bounded-relation rank dim R (K<=3) and the finite slack of (1)/(2)."""
import itertools, math
def run(x0, n, sg):
    xs=[x0]; bits=[]
    for _ in range(n):
        x=xs[-1]; b=x&1; bits.append(b); xs.append((3*x+sg)//2 if b else x//2)
    return xs,bits
def rank_rel(Cs,K):
    from fractions import Fraction as F
    basis=[];piv=[]
    for v in itertools.product(range(-K,K+1),repeat=len(Cs)):
        if not any(v) or sum(a*c for a,c in zip(v,Cs)): continue
        r=[F(a) for a in v]
        for bb,p in zip(basis,piv):
            if r[p]: c=r[p]; r=[x-c*y for x,y in zip(r,bb)]
        nz=[i for i,x in enumerate(r) if x]
        if nz: p=nz[0]; c=r[p]; basis.append([x/c for x in r]); piv.append(p)
    return len(basis)
for sg,x0 in ((1,927),(1,27),(-1,25633)):
    Y=x0; b=Y.bit_length()-1; k=4 if x0!=27 else 4
    n=k*b; xs,bits=run(x0,n,sg)
    Cs=[]
    for j in range(k):
        s,e=j*b,(j+1)*b; C=0
        for i,t in enumerate(bits[s:e]): C=3**t*C+sg*t*2**i
        Cs.append(C)
    print("3x%+d x0=%d b=%d n=%d min x_t(t>=1)=%d ends/x0=%s C=%s" % (sg,x0,b,n,min(xs[1:]),[round(xs[(j+1)*b]/x0,3) for j in range(k)],Cs))
    for K in (1,2,3): print("   K=%d dim R=%d" % (K,rank_rel(Cs,K)))
    print("   (1) with J=all: log2 x0 + sum log2(1+|C|) - n = %.2f" % (math.log2(x0)+sum(math.log2(1+abs(c)) for c in Cs)-n))
