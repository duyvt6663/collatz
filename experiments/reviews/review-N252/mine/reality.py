"""Reality and control checks for N252 (independent).
(1) Two-sided reality control: on real orbit segments (3x+1, 3x-1, 5x+1) count the line-hittable
    triples among the first n starts at the author's n = floor(log_B(Y/(6(x+1)))), shared model.
    If none, the minimum menu is exactly ceil(n/2); compare with the smallest M allowed by (2).
(2) Inversion of (2): smallest M with n <= 2M + (log2(x+1)+4aM+1)(a^M-1)/(a-1), a = log2 3,
    against log n / log a.
(3) Size bound of section 2 on every maximal periodic run (period <= 8) of real orbits.
(4) Section 4 algebra: F_C(a) = b  <=>  AC = CB, and the intercept formula for A^k C B^(m-k).
"""
import math, random
from fractions import Fraction as Fr

def orbit(x, L, K=3, S=1):
    y=[x]; w=[]; A=[0]
    for _ in range(L):
        t=y[-1]; b=t&1; w.append(b)
        y.append((K*t+S)//2 if b else t//2); A.append(A[-1]+b)
    return y,w,A

def feasible(pts):
    pts=sorted(pts)
    (u1,z1,e1),(u2,z2,e2),(u3,z3,e3)=pts
    if u1==u2 or u2==u3: return None
    lam=Fr(u3-u2,u3-u1); d=z2-lam*z1-(1-lam)*z3
    return abs(d)<=e2+lam*e1+(1-lam)*e3

al = math.log2(3)
def Mmin(n, x, a=al):
    M=1
    while n > 2*M + (math.log2(x+1)+4*a*M+1)*(a**M-1)/(a-1): M+=1
    return M

def reality(label, x, h, K=3, S=1):
    B = 9 if K==3 else 25
    y,w,A = orbit(x, h+200, K, S)
    Y=y[h]
    if Y <= 6*(x+1)*B**3:
        return f'{label}: x={x} h={h} Y/x={Y/x:.3g}: n<3, nothing to test'
    n=0
    while Y >= 6*(x+1)*B**(n+1): n+=1
    n=min(n,90)
    assert len(set(y[:n]))==n
    pts=[]
    for i in range(n):
        q=Fr(K**(A[h+i]-A[i]),2**h); pts.append((y[i],y[h+i]/q,Fr(1,2)/q))
    hits=0; tot=0
    for k in range(2,n):
        for j in range(1,k):
            for i in range(j):
                tot+=1
                if feasible([pts[i],pts[j],pts[k]]): hits+=1
    a = math.log2(K)
    lb = Mmin(n, x, a)
    exact = f'menu = ceil(n/2) = {-(-n//2)}' if hits==0 else 'menu <= ceil(n/2), triples exist'
    return f'{label}: x bits={x.bit_length()} h={h} log2(Y/x)={math.log2(Y/x):.1f} n={n} hit triples {hits}/{tot}; {exact}; bound (2) gives M >= {lb}; log n/log a = {math.log(n)/math.log(a):.2f}'

print('== (1) reality control, shared model, author n = floor(log_B(Y/(6(x+1)))) ==')
random.seed(7)
for k in (60,100,200,400):
    print(reality(f'3x+1 climber 2^{k}-1', (1<<k)-1, k))
print(reality('3x+1 glide 2788008987 at its peak', 2788008987, max(range(448), key=lambda t: orbit(2788008987,448)[0][t])))
for _ in range(4):
    x=random.getrandbits(256)|1; y,_,_=orbit(x,400); h=max(range(400),key=lambda t:y[t])
    print(reality('3x+1 random 256-bit seed at its peak', x, h))
for k in (60,200):
    print(reality(f'3x-1 climber 2^{k}-1', (1<<k)-1, k, 3, -1))
for h in (300,600,1000,1500):
    print(reality('5x+1 seed 7 (believed divergent)', 7, h, 5, 1))

print('== (2) inversion of (2) for a fixed seed ==')
for x in (1, 2**60):
    for n in (10,100,10**3,10**6,10**9,10**18):
        print(f'x={x if x<100 else "2^60"} n={n:.0e}: smallest M allowed {Mmin(n,x)}, log n/log(log2 3) = {math.log(n)/math.log(al):.1f}')

print('== (3) size bound l <= log2(x+1) + f a + alpha p on maximal periodic runs ==')
f=math.log2(1.5)
worst=-1e9; runs=0
for S in (1,-1):
    for x in list(range(3, 1<<14, 2)) + [(1<<k)-1 for k in range(3,80)] + [random.getrandbits(120)|1 for _ in range(200)]:
        y,w,_=orbit(x,300,3,S)
        L=len(w)
        # truncate before first repeated state
        seen={}; cut=L
        for t,v in enumerate(y[:L]):
            if v in seen: cut=t; break
            seen[v]=t
        w=w[:cut]
        for p in range(1,9):
            a=0
            while a+p<len(w):
                l=p
                while a+l<len(w) and w[a+l]==w[a+l-p]: l+=1
                if l>=2*p and a+p<cut:
                    runs+=1
                    slack = l - (math.log2(x+1)+f*a+(1+f)*p)
                    worst=max(worst,slack)
                a+=max(1,l-p+1) if l>=2*p else 1
print(f'runs checked {runs}; max of l - bound = {worst:.3f} (must be <= 0)')

print('== (4) section 4 algebra ==')
from itertools import product
def F(word):
    s,c=Fr(1),Fr(0)
    for b in word: s,c=3**b*s/2,(3**b*c+b)/2
    return s,c
cnt=eq=0
for p in range(1,5):
    for Aw in product((0,1),repeat=p):
        for Bw in product((0,1),repeat=p):
            if sum(Aw)!=sum(Bw): continue
            sA,cA=F(Aw); sB,cB=F(Bw)
            if sA==1: continue
            a=cA/(1-sA); b=cB/(1-sB)
            for lc in range(0,5):
                for Cw in product((0,1),repeat=lc):
                    sC,cC=F(Cw); cnt+=1
                    lhs=(sC*a+cC==b); rhs=(Aw+Cw==Cw+Bw)
                    assert lhs==rhs
                    eq+=lhs
                    for m_ in (3,):
                        for k in range(m_+1):
                            s,c=F(Aw*k+Cw+Bw*(m_-k))
                            lam=sA
                            assert s==sC*lam**m_ and c==b-sC*lam**m_*a+lam**(m_-k)*(sC*a+cC-b)
print(f'(A,B,C) cases {cnt}; F_C(a)=b exactly when AC=CB in all; equalities {eq}; intercept formula verified')
