"""Independent checks for W187 (referee). Exact integers/Fractions; Decimal for the constant."""
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as F
import random
getcontext().prec = 60
ln = lambda x: Dm(x).ln()
tau = ln(9)/ln(9)  # placeholder
tau = (ln(9) - ln(8)) / ln(9)
q = (1 - tau).sqrt()
dstar = (1 - q) / 2
alt = (1 - (Dm(3)*ln(2)/(Dm(2)*ln(3))).sqrt()) / 2     # closed form (1 - sqrt(log_9 8))/2
Rstar = 1 + 1/q
print("tau            =", +tau)
print("d* (doc form)  =", +dstar)
print("d* closed form =", +alt, " equal:", abs(dstar-alt) < Dm(10)**-50)
print("R*             =", +Rstar)
# minimise f(R) = (1-tau)R + R/(R-1) on a fine grid and compare with (1+q)^2
best = min(((1-tau)*R + R/(R-1), R) for R in (Dm(1)+Dm(i)/Dm(100000) for i in range(1, 400000)))
print("grid min f     =", +best[0], "at R =", +best[1], " (1+q)^2 =", +(1+q)**2)
# solve tau(1-d)/d = (1+q)^2 for d
print("solved d       =", +(tau/((1+q)**2+tau)))

# ---- exact identity / product bound on realised words ----
def least_start(w):
    n=len(w); D=8**n
    z=(-sum(b*8**i*pow(9,-1-i,D) for i,b in enumerate(w)))%D or D
    Z=[z]
    for b in w:
        u=9*Z[-1]+b; assert u%8==0; Z.append(u//8)
    return Z
def vp(x,p):
    x=abs(x); v=0
    while x%p==0: x//=p; v+=1
    return v
def absp(x,p): return F(1, p**vp(x,p))
random.seed(1)
checked=0; worst=F(0)
for trial in range(3000):
    n=random.randint(8,90)
    # words with long runs: concatenate random-length runs
    w=[]; bit=random.randint(0,1)
    while len(w)<n:
        w+= [bit]*random.choice([1,1,2,3,5,8,13,21]); bit^=1
    w=w[:n]
    Z=least_start(w)
    cuts=[0]+[i for i in range(1,n) if w[i]!=w[i-1]]+[n]
    runs=[(a,b) for a,b in zip(cuts,cuts[1:]) if b<n]   # maximal runs finished inside the word
    if not runs: continue
    k=random.randint(1,min(5,len(runs)))
    sel=sorted(random.sample(runs,k))
    s=sel[0][0]; m=sel[-1][1]; S=sum(e-a for a,e in sel)
    x=[9**(m-s)*(Z[s]+w[s])]
    for j in range(k-1):
        e=sel[j][1]; s2=sel[j+1][0]
        P=sum((w[i]-w[i-1])*8**(i-e)*9**(s2-i) for i in range(e,s2+1))
        assert F(1,9) <= F(abs(P),9**(s2-e)) <= 1
        x.append(8**(e-s)*9**(m-s2)*P)
    assert sum(x)==8**(m-s)*(Z[m]+w[m-1])
    for j in range(1,k):
        assert F(abs(x[j]),abs(x[j-1])) <= 9*F(8,9)**(sel[j-1][1]-sel[j-1][0])   # doc's 1-based run j = sel[j-1]
    # exact S-product: infinity and 3: coordinate forms; 2: sum replaces coordinate 0
    prod=F(1)
    for xj in x: prod*=abs(xj)*absp(xj,3)
    prod*=absp(sum(x),2)
    for xj in x[1:]: prod*=absp(xj,2)
    bound=(Z[0]+1)*F(9,8)**m/F(9)**S
    assert prod<=bound, (w,sel)
    if k==1: assert prod>=1
    worst=max(worst,prod/bound)
    checked+=1
print("random selections checked:",checked,"; max product/bound =",float(worst))
# effective single-run bound: h <= tau*(i+h) + log_9(Z0+1)
import math
for trial in range(2000):
    n=random.randint(5,60); w=[random.randint(0,1) for _ in range(n)]
    Z=least_start(w)
    cuts=[0]+[i for i in range(1,n) if w[i]!=w[i-1]]+[n]
    for a,e in zip(cuts,cuts[1:]):
        h=e-a
        assert 8**h <= Z[a]+w[a] <= (Z[0]+1)*F(9,8)**a
print("single-run divisibility bound 8^h | Z_s+b_s <= (Z0+1) r^s: ok")

# ---- section 3 schedule, exact integers ----
import fractions
taus=float(tau); R=float(Rstar)
h=[]; ends=[]; tot=0
for i in range(1,70):
    hi=int(Dm(Rstar)**i); h.append(hi); tot+=hi
    ends.append(int((Dm(tot)/tau).to_integral_value(rounding='ROUND_CEILING')))
for i in range(1,len(h)):
    start=ends[i]-h[i]
    assert start-ends[i-1]>=1          # room for a filler gap
    assert sum(h[:i+1]) <= tau*ends[i] # record cells fit at each record end
ratios=[F(h[i-1], ends[i]-h[i]+h[i-1]) for i in range(1,len(h))]
for i in (10,20,40,68): print("tie ratio at record",i, float(ratios[i-1]))
print("target d* =", float(dstar))
