
# Independent check of W123 (review-W122-W123-N148).
import math, random, sys
from fractions import Fraction as F
sys.setrecursionlimit(10000)

def T(x,sg=1): return (3*x+sg)//2 if x%2 else x//2
def path(x,n,sg=1):
    xs=[x]
    for _ in range(n): xs.append(T(xs[-1],sg))
    return xs
def Qs(xs):
    n=len(xs)-1; X=xs[-1]; out={}
    for i in range(n):
        a=sum(x%2 for x in xs[i:n])
        out[i]=F(2**(n-i)*X,3**a)-xs[i]
    return out
def lhs_rhs(xs):
    n=len(xs)-1
    od=[i for i in range(n) if xs[i]%2]
    if not od: return None
    Q=Qs(xs)
    j=od[-1]
    lhs=sum(1/Q[i] for i in od)
    rhs=3*(1+math.log(1+3*xs[j]))
    return float(lhs),rhs,min(Q[i] for i in od)
# (a) inequality on many 3n+1 paths, including long ones, report worst ratio
random.seed(7); worst=0; cnt=0
for _ in range(3000):
    x=random.choice([random.randrange(1,10**6), random.getrandbits(random.choice([64,200,400]))|1])
    n=random.choice([5,20,60,150,400])
    r=lhs_rhs(path(x,n))
    if r is None: continue
    cnt+=1
    assert r[2]>=F(1,3)
    worst=max(worst,r[0]/r[1])
print('(a) 3n+1 paths',cnt,'worst lhs/rhs',round(worst,4))
# trivial cycle: 1 -> 2 -> 1 for many laps
r=lhs_rhs(path(1,2000)); print('    seed 1, 2000 steps: lhs',round(r[0],4),'rhs',round(r[1],4))
# (b) mirror 3n-1: the same inequality with the same formula fails on the cycle 5 -> 7 -> 10 -> 5
for laps in (10,50,200):
    xs=path(5,3*laps,-1)
    n=len(xs)-1; od=[i for i in range(n) if xs[i]%2]; Q=Qs(xs); j=od[-1]
    lhs=sum(1/abs(Q[i]) for i in od); rhs=3*(1+math.log(1+3*xs[j]))
    print('(b) mirror cycle 5-7-10, laps',laps,': sum 1/|Q_i| =',round(float(lhs),3),' W123 rhs =',round(rhs,3),' Q_last =',Q[j])
# (c) brute-force supremum of z over ALL integer rivals with the same odd count, delay <= H
def sup_z(xs,H,coprime=False):
    n=len(xs)-1; od=[i for i in range(n) if xs[i]%2]
    # reverse states: (y, h) after k inverse odd moves; actual reverse gaps
    X=xs[-1]; states={(X,0)}; prev=n; best={}
    for i in reversed(od):
        t=prev-i; new=set()
        for y,h in states:
            for s in range(1,t+H-h+1):
                v,rm=divmod((y<<s)-1,3)
                if rm or v<=0: continue
                h2=h+s-t
                if h2<0 or h2>H: 
                    if h2>H: break
                    # negative delays allowed too
                if h2>H: break
                if coprime and v%3==0: continue
                new.add((v,h2))
        states=new
        zs=[F(y,2**h)-xs[i] for y,h in states if h>=0] if states else []
        best[i]=max(zs) if zs else None
        prev=i
    return best
viol=0; rows=[]
for seed,n in [(27,12),(97,14),(325791,21),(703,16),(255,15)]:
    xs=path(seed,n); Q=Qs(xs)
    b6=sup_z(xs,6); b14=sup_z(xs,14); bc=sup_z(xs,14,True)
    for i in b14:
        for b in (b6[i],b14[i],bc[i]):
            if b is not None and not b<Q[i]: viol+=1
    i0=min(b14)
    rows.append((seed,n,'date',i0,'Q',float(Q[i0]),'maxz H=6',float(b6[i0]),'H=14',float(b14[i0]),'H=14 coprime',float(bc[i0]) if bc[i0] is not None else None))
print('(c) violations of z<Q_i:',viol)
for r_ in rows: print('   ',r_)
# (d) W122 construction: Q_i at block boundaries < 2, and the number of odd dates with Q_i<=2
def seed_of(blocks):
    bits=[]
    for L,p in blocks:
        for g in [1]*L+[2]+[1]*p+[3]: bits+= [1]+[0]*(g-1)
    bits.append(1); n=len(bits)-1; w=1
    for i in range(1,n+1):
        x=path(w,i)[-1]
        if x%2!=bits[i]: w+=2**i
    return w,n
for bl in ([(4,1)]*40,[(4,50)]*6,[(4,5),(9,3),(4,1)]*10):
    w,n=seed_of(bl); xs=path(w,n); Q=Qs(xs)
    bnd=[]; pos=0
    for L,p in bl: bnd.append(pos); pos+=L+p+5
    od=[i for i in range(n) if xs[i]%2]
    small=sum(1 for i in od if Q[i]<=2)
    j=od[-1]
    print('(d) blocks',len(bl),'N',n,'max Q at block starts',round(float(max(Q[b] for b in bnd)),4),
          'odd dates with Q<=2:',small,' W123 cap 6(1+log(1+3x_j)) =',round(6*(1+math.log(1+3*xs[j])),1))
