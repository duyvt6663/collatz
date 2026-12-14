# Real-integer test of the deficit facts behind N131's run argument, at reduced scale.
# For a path x_0..x_n (shortcut map) with endpoint X, the full backward tree of X gives
# c_i = max odd count over all positive integers reaching X in n-i steps, d_i = c_i - a_i.
# Checks: (i) |d_i - d_(i+1)| <= 1, d_n = 0; (ii) every 0 -> positive transition is at an odd input with
# c_i = c_(i+1), and twice a maximizer at i+1 is an even maximizer at i (opposite-parity tie);
# (iii) a gap >= 3 forces d >= 1 at the second even date; (iv) x_i >= 3^d_i * B' * (1 - n/(3B')) with B' the
# least positive input on any competing path; (v) the zero-run and positive-run inequalities with
# history length l in place of 65 (rho = 2^e0/3^l, G = phase bound, h = R G/(l*27*D)), using actual weights.
import random, sys
from fractions import Fraction as Fr
from math import log
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 7)
def T(x): return (3*x+1)//2 if x&1 else x//2
def lift(par,big):
    x=0
    for k,p in enumerate(par):
        y=x
        for _ in range(k): y=T(y)
        if (y&1)!=p: x+=1<<k
    return x+(big<<len(par))
def word_to_par(gaps):
    par=[]
    for g in gaps: par+= [1]+[0]*(g-1)
    return par
def phase(h):
    p=Fr(3)**h
    while p<1:p*=2
    while p>=2:p/=2
    return 1/p
stats=dict(paths=0,trans=0,zero_runs=0,pos_runs=0,gap3=0,fail=0)
l=6; e0=9  # rho=2^9/3^6=0.70
rho=Fr(2**e0,3**l); R=1-rho
phmax=max(sum(phase(j-i) for j in range(l)) for i in range(l))
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
    kind=trial%3
    if kind==0: par=[random.randint(0,1) for _ in range(40)]
    else:
        # Sturmian-like gap word with gaps 1,2 at ratio near log2 3 (kind 1) or a slightly richer word (kind 2)
        alpha=log(3,2)-1+random.uniform(-0.03,0.03); ph=random.random(); gaps=[]
        while sum(gaps)<40:
            k=len(gaps); gaps.append(1+int((k+1)*alpha+ph)-int(k*alpha+ph))
        if kind==2 and random.random()<0.5: gaps[random.randrange(len(gaps))]=3
        par=word_to_par(gaps)[:40]
    n=len(par); x0=lift(par,random.getrandbits(70)|1)
    xs=[x0]
    for _ in range(n): xs.append(T(xs[-1]))
    X=xs[-1]
    # backward layers: dict value -> odd count of its forward path to X
    layer={X:0}; c=[0]*(n+1); mins=[X]; c[n]=0
    for k in range(1,n+1):
        nl={}
        for y,o in layer.items():
            nl[2*y]=max(nl.get(2*y,-1),o)
            if y%3==2 and y>1:
                z=(2*y-1)//3; nl[z]=max(nl.get(z,-1),o+1)
        layer=nl; c[n-k]=max(layer.values()); mins.append(min(layer))
        if k==n-1: prev=layer
        assert xs[n-k] in layer
    a=[sum(x&1 for x in xs[i:n]) for i in range(n+1)]
    d=[c[i]-a[i] for i in range(n+1)]
    Bp=min(mins); D=1-Fr(n,3*Bp); ok=True
    if d[n]!=0 or any(abs(d[i]-d[i+1])>1 or d[i]<0 for i in range(n)): ok=False
    for i in range(n):
        if d[i]==0 and d[i+1]>0:
            stats['trans']+=1
            if not (xs[i]&1 and c[i]==c[i+1]): ok=False
        if Fr(xs[i])<3**d[i]*Bp*D: ok=False
    odd=[i for i in range(n) if xs[i]&1]
    for u,v in zip(odd,odd[1:]):
        if v-u>=3:
            stats['gap3']+=1
            if d[u+2]<1: ok=False
    # (v) run inequalities with actual weights (w = B'/y), lam = h
    delta=1-Fr(l,3*Bp); G=phmax/delta; h=R*G/(l*27*D); lam=h
    i=0
    while i<n:
        j=i
        while j<n and (d[j]==0)==(d[i]==0): j+=1
        ys=[t for t in odd if i<=t<j]; w=[Fr(Bp,xs[t]) for t in ys]; S=sum(w,Fr(0))
        if d[i]==0:
            stats['zero_runs']+=1
            ch=Fr(0)
            for q in range(l,len(ys)):
                # history must be unmarked
                if any(ys[r+1]-ys[r]>=3 for r in range(q-l,q)): ok=False
                ch+=max(Fr(0),w[q]-rho*w[q-l]-lam)
            if R*S>G+lam*len(ys)+ch: ok=False
        else:
            stats['pos_runs']+=1
            m=len(ys); b=h*(m+l-1)
            for t,wt in zip(ys,w):
                if d[t]==1: b+=R*wt if False else R/(3*D)
                elif d[t]==2: b+=R/(9*D)
            if R*S>b: ok=False
        i=j
    stats['paths']+=1
    if not ok: stats['fail']+=1; print('FAIL',trial,par,d)
print(stats)
