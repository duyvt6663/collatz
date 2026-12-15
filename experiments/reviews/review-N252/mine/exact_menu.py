"""Exact minimum shared-model menu on the first n starts (half-unit hits), for n <= 18.
A set of windows is hit by one line iff every 3 of them are (Helly's theorem: each constraint is a
strip in the (alpha, beta) plane).  Exact rational arithmetic; set cover by DP over subsets.
Also reports the minimum when all windows must share one odd count (per-type model)."""
import math, sys
from fractions import Fraction as Fr
from itertools import combinations

def orbit(x, L, K=3, S=1):
    y=[x]; w=[]; A=[0]
    for _ in range(L):
        t=y[-1]; b=t&1; w.append(b)
        y.append((K*t+S)//2 if b else t//2); A.append(A[-1]+b)
    return y,w,A

def feasible(p3):
    p3=sorted(p3)
    (u1,z1,e1),(u2,z2,e2),(u3,z3,e3)=p3
    lam=Fr(u3-u2,u3-u1); d=z2-lam*z1-(1-lam)*z3
    return abs(d)<=e2+lam*e1+(1-lam)*e3

def min_menu(x, h, n, K=3, S=1):
    y,w,A=orbit(x,h+n+2,K,S)
    pts=[]
    for i in range(n):
        q=Fr(K**(A[h+i]-A[i]),2**h); pts.append((y[i],y[h+i]/q,Fr(1,2)/q))
    bad=set()
    for t in combinations(range(n),3):
        if not feasible([pts[i] for i in t]): bad.add(t)
    good=[]
    for mask in range(1,1<<n):
        idx=[i for i in range(n) if mask>>i&1]
        if len(idx)<=2 or all(t not in bad for t in combinations(idx,3)):
            good.append(mask)
    # keep maximal good sets only
    gs=set(good)
    maximal=[g for g in good if not any((g|(1<<i)) in gs for i in range(n) if not g>>i&1)]
    full=(1<<n)-1
    INF=99; dp=[INF]*(1<<n); dp[0]=0
    for z in range(1,1<<n):
        low=z&-z
        best=INF
        for g in maximal:
            if g&low:
                v=dp[z&~g]+1
                if v<best: best=v
        dp[z]=best
    return dp[full], ''.join(map(str,w[:n])), len(maximal)

B=9
for label,x,K,S in [('3x+1 2^60-1',(1<<60)-1,3,1),('3x+1 2^100-1',(1<<100)-1,3,1),
                    ('3x-1 2^60+1',(1<<60)+1,3,-1),('3x-1 2^100+1',(1<<100)+1,3,-1),
                    ('3x+1 lifted N252 example',None,3,1)]:
    if x is None:
        def lift(w):
            x=y=1<<len(w); m=1
            for j,b in enumerate(w):
                if y%2!=b: x+=1<<j; y+=m
                y=(3**b*y+b)//2; m*=3**b
            return x
        U=tuple(map(int,'11010001101010')); w=U+(1,)*104+U; x=lift(w); h=118
    else:
        yy=orbit(x,400,K,S)[0]; h=max(range(1,400), key=lambda t: yy[t])  # peak date
        h=min(h, 300)
    y,_,_=orbit(x,h,K,S); Y=y[h]
    n=0
    while Y>=6*(x+1)*B**(n+1): n+=1
    n=min(n,16)
    M,word,nm=min_menu(x,h,n,K,S)
    print(f'{label}: h={h} n={n} first parities {word} -> exact minimum shared menu {M} (maximal hit sets {nm}); ceil(n/2)={-(-n//2)}; log n/log(log2 3)={math.log(n)/math.log(math.log2(3)):.2f}', flush=True)

# the author's own n = 14 (all 14 windows share one odd count there)
def lift(w):
    x=y=1<<len(w); m=1
    for j,b in enumerate(w):
        if y%2!=b: x+=1<<j; y+=m
        y=(3**b*y+b)//2; m*=3**b
    return x
U=tuple(map(int,'11010001101010')); w=U+(1,)*104+U
print('N252 example at n=14, h=118: exact minimum half-unit menu', min_menu(lift(w),118,14)[0])
