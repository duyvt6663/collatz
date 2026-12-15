"""Gating controls from review-regroup-N174-N243 applied to N252 section 1 (independent).
(a) Normalisation: how accurate is the trivial scale-aware rule y_{h+i} ~ q_i * y_i (one line, L(u)=u)?
    Compare its worst relative error with 1/x and with the relative tolerance 1/(6(x+1)9^n) that the
    determinant argument tolerates.
(b) Destination controls: (i) replace each destination by round(m'_i (Y + R_i~)) with R_i~ uniform in the
    allowed envelope [0, (2^i-1)/3] (same far parity, fake additive part); (ii) permute the real
    destinations among the n windows.  Count line-hit triples above threshold and whether they commute.
"""
import math, random
from fractions import Fraction as Fr
random.seed(1252)

def orbit(x, L, K=3, S=1):
    y=[x]; w=[]; A=[0]
    for _ in range(L):
        t=y[-1]; b=t&1; w.append(b)
        y.append((K*t+S)//2 if b else t//2); A.append(A[-1]+b)
    return y,w,A
def feasible(p3):
    p3=sorted(p3)
    (u1,z1,e1),(u2,z2,e2),(u3,z3,e3)=p3
    if u1==u2 or u2==u3: return None
    lam=Fr(u3-u2,u3-u1); d=z2-lam*z1-(1-lam)*z3
    return abs(d)<=e2+lam*e1+(1-lam)*e3
def lift(w, K=3, S=1):
    x=v=1<<len(w); mm=1
    for j,b in enumerate(w):
        if v%2!=b: x+=1<<j; v+=mm
        v=(K*v+S*b)//2 if b else v//2; mm*=K**b
    return x

cases=[('3x+1 2^60-1',(1<<60)-1,60,3,1),('3x+1 2^200-1',(1<<200)-1,200,3,1),('3x-1 2^100+1',(1<<100)+1,104,3,-1),
       ('5x+1 seed 7',7,1000,5,1)]
U=tuple(map(int,'11010001101010')); wN=U+(1,)*104+U
cases.append(('N252 lifted example',lift(wN),118,3,1))
for _ in range(6):
    u=[random.randint(0,1) for _ in range(random.randint(6,10))]
    if random.random()<0.5: u=(u[:2]*9)[:len(u)]
    ww=u+[1]*random.randint(60,90)+u
    cases.append(('random lifted u+1^k+u',lift(ww),len(ww)-len(u),3,1))

print('== (a) normalisation control ==')
for label,x,h,K,S in cases[:5]:
    B=9 if K==3 else 25
    y,w,A=orbit(x,h+80,K,S); Y=y[h]
    n=0
    while Y>=6*(x+1)*B**(n+1): n+=1
    rel=max(abs(Fr(y[h+i])-Fr(K**(A[h+i]-A[i]),2**h)*y[i])/y[h+i] for i in range(n))
    print(f'{label}: n={n}; single line L(u)=u: worst relative error {float(rel):.3g}; 1/x = {1/x:.3g}; '
          f'relative tolerance allowed by the determinant 1/(6(x+1){B}^n) = {1/(6*(x+1)*B**n):.3g}')

print('== (b) destination controls ==')
for mode in ('envelope','permute'):
    hits=bad=tested=0
    for label,x,h,K,S in cases:
        if K!=3: continue
        y,w,A=orbit(x,h+80,K,S); Y=y[h]
        n=0
        while Y>=6*(x+1)*9**(n+1): n+=1
        n=min(n,30)
        m=[Fr(3**A[i],2**i) for i in range(len(A))]
        dest=[y[h+i] for i in range(n)]
        if mode=='envelope':
            dest=[]
            for i in range(n):
                mp=m[h+i]/m[h]; Rt=Fr(random.randint(0,10**6),10**6)*Fr(2**i-1,3)
                v=mp*(Y+S*Rt); dest.append(int(v+Fr(1,2)))
        else:
            random.shuffle(dest)
        pts=[]
        for i in range(n):
            q=Fr(3**(A[h+i]-A[i]),2**h); pts.append((y[i],dest[i]/q,Fr(1,2)/q))
        for k in range(2,n):
            thr = 4 if mode=='envelope' else 3       # rounding adds 1/2 to the tolerance: E=1 -> factor 4
            if Y <= thr*(x+1)*9**(k+1): continue
            for j in range(1,k):
                for i in range(j):
                    tested+=1
                    f=feasible([pts[i],pts[j],pts[k]])
                    if f:
                        hits+=1
                        if w[i:j]+w[j:k]!=w[j:k]+w[i:j]: bad+=1
    print(f'{mode}: triples above threshold {tested}, line-hit {hits}, hit but non-commuting {bad}')
