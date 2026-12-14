# Independent checks for N146 (referee, 14 Dec 2026). Standard library only.
from decimal import Decimal as Dm, getcontext
from math import comb, log
import random, itertools
getcontext().prec = 60
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
q = ln2/ln3; p = 2 - 1/q
def H(u):
    u = Dm(u)
    return -(u*u.ln() if u>0 else 0) - ((1-u)*(1-u).ln() if u<1 else 0)
def J(v):
    v = Dm(v)
    return (1+v)*(1+v).ln() - (v*v.ln() if v>0 else 0)
def f(beta):
    d = beta/q
    return H(p+2*d) + J(d)
# 1. consistency: q*max_d f equals H(q) (all binary words with odd density q)
lo, hi = Dm(0), (1-p)/2*q
for _ in range(200):
    m1 = lo+(hi-lo)/3; m2 = hi-(hi-lo)/3
    if f(m1) < f(m2): lo = m1
    else: hi = m2
bmax = (lo+hi)/2
print('argmax beta=%.10f  q*max f=%.12f  H(q)=%.12f' % (bmax, q*f(bmax), H(q)))
# 2. exact threshold beta*(P): smallest beta with f(beta) >= ln3/P (f increasing on [0,bmax])
table = [(Dm('1.06'),'8.447'),(Dm('1.10'),'6.190'),(Dm('1.20'),'3.647'),(Dm('1.2664'),'2.617'),
         (Dm('1.30'),'2.198'),(Dm('1.40'),'1.220'),(Dm('1.50'),'0.529'),(Dm('1.60'),'0.0581'),
         (Dm('1.61'),'0.0246'),(Dm('1.618'),'0.0018')]
for P, claim in table:
    target = ln3/P
    a, b = Dm(0), bmax
    assert f(b) > target
    for _ in range(200):
        m = (a+b)/2
        if f(m) < target: a = m
        else: b = m
    print('P=%s  beta*=%.6f%%  claimed >%s%%  ok=%s' % (P, float(a*100), claim, Dm(claim) < a*100))
print('P at beta=0: ln3/H(p) = %.12f' % (ln3/H(p)))
# 3. exact count: words of length k with A ones, B=sum floor(run/2), U=#even runs
#    equals binom(A+1,U)*binom(B+A,A)
for k in range(1, 17):
    cnt = {}
    for w in range(1<<k):
        bits = [(w>>i)&1 for i in range(k)]
        A = sum(bits); runs=[]; r=0
        for x in bits:
            if x: runs.append(r); r=0
            else: r+=1
        runs.append(r)
        B = sum(m//2 for m in runs); U = sum(1 for m in runs if m%2==0)
        cnt[(A,B,U)] = cnt.get((A,B,U),0)+1
    for (A,B,U),c in cnt.items():
        assert U == A+1-(k-A-2*B)
        assert c == comb(A+1,U)*comb(B+A,A), (k,A,B,U,c)
print('word-count identity exact for all k<=16')
# 4. on actual trajectories (both signs): count of inputs = 4 mod 6 (3n+1), = 2 mod 6 (3n-1),
#    versus B computed from the window's parity word; |difference| <= 1 for every window
random.seed(1)
for sign in (1,-1):
    worst=0; nwin=0
    for trial in range(10):
        x = random.getrandbits(400)|1
        xs=[]
        for i in range(6000):
            xs.append(x); x = (3*x+sign)//2 if x&1 else x//2
        par=[v&1 for v in xs]; res = 4 if sign==1 else 2
        for _ in range(3000):
            s = random.randrange(1, 5000); k = random.randrange(1, 600)
            W = par[s:s+k]; true = sum(1 for v in xs[s:s+k] if v%6==res)
            runs=[]; r=0
            for b in W:
                if b: runs.append(r); r=0
                else: r+=1
            runs.append(r)
            B = sum(m//2 for m in runs)
            worst=max(worst,abs(B-true)); nwin+=1
            # runs other than the leading one are exact
            first = W.index(1) if 1 in W else len(W)
            tail = W[first:]; runs=[]; r=0
            for b in tail:
                if b: runs.append(r); r=0
                else: r+=1
            runs.append(r)
            assert sum(m//2 for m in runs) == sum(1 for v in xs[s+first:s+k] if v%6==res)
    print('sign %+d: %d windows, max |B - true count| = %d' % (sign, nwin, worst))
    assert worst <= 1
# 5. perspective (Jensen) step: E[n g(X/n)] <= E[n] g(E X/E n) for g = H on [0,1], J on [0,inf)
random.seed(2)
Hf = lambda u: -(u*log(u) if u>0 else 0)-((1-u)*log(1-u) if u<1 else 0)
Jf = lambda v: (1+v)*log(1+v)-(v*log(v) if v>0 else 0)
for _ in range(20000):
    m = random.randrange(1,6)
    ns=[random.randrange(1,50) for _ in range(m)]; ws=[random.random() for _ in range(m)]
    s=sum(ws); ws=[w/s for w in ws]
    us=[random.randrange(0,n+1) for n in ns]; bs=[random.randrange(0,60) for n in ns]
    En=sum(w*n for w,n in zip(ws,ns))
    lhs=sum(w*n*Hf(u/n) for w,n,u in zip(ws,ns,us)); rhs=En*Hf(sum(w*u for w,u in zip(ws,us))/En)
    assert lhs<=rhs+1e-9
    lhs=sum(w*n*Jf(b/n) for w,n,b in zip(ws,ns,bs)); rhs=En*Jf(sum(w*b for w,b in zip(ws,bs))/En)
    assert lhs<=rhs+1e-9
print('perspective-Jensen inequality: 20000 random mixtures ok')
# 6. binomial bounds used: ln C(n,U) <= n H(U/n); ln C(B+A,A) <= (A+1) J(B/(A+1))
for n in range(1,200):
    for U in range(0,n+1):
        assert log(comb(n,U)) <= n*Hf(U/n)+1e-9
for A in range(0,150):
    for B in range(0,150):
        assert log(comb(B+A,A)) <= (A+1)*Jf(B/(A+1))+1e-9
print('binomial entropy bounds ok')
