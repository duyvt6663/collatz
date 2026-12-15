"""Exact grouped exclusion. Python 3.10+. Run with assertions enabled."""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import groupby
from calibration import D,E,L,geom

X=1<<71
LIMIT=140
CEIL=10**32
# Rhin ceiling. For K>=10^32, x_min < 140 * exp(13.3*(0.46057+ln K)).
# log2(x_min+1) < 18+14 log2 K. Its ratio to K decreases on this ray.
assert F('13.3')*F('.46057') < 9*L and LIMIT<256
assert CEIL < 2**107 and geom(LIMIT)*(18+14*107)<CEIL

def neighbors(stop):
    p,q,r,s=1,1,2,1
    while q+s<=stop:
        x,y=p+r,q+s
        if x<D*y: p,q=x,y
        else:
            assert x>E*y
            r,s=x,y
    assert p<D*q and r>E*s and r*q-p*s==1
    return p,q,r,s

def gap(stop):
    _,_,r,s=neighbors(stop)
    return (r-E*s)*L

# End each interval immediately before the next upper record.
cuts=[1,4640282259296926456,27444133206411171953,77692117359936589403,
      205632218873398596256,7941964418702608664581,CEIL]
ranges=[(a,b-1,gap(b-1)) for a,b in zip(cuts,cuts[1:])]
assert ranges[0][2]*X>LIMIT

def load(file='rises.txt'):
    data={}
    for row in open(file):
        if row.startswith('#'): continue
        r,n,b,*w=map(int,row.split())
        assert len(w)==2*r-1 and sum(w[::2])==b and min(w)>0 and (r,n) not in data
        data[r,n]=b
    return data

def prepare(data):
    grids={r:sorted((n,b) for (s,n),b in data.items() if s==r) for r in (2,3,4,5)}
    # A cycle-specific cap may be smaller at a larger grid point.
    for pts in grids.values():
        for j in range(len(pts)-2,-1,-1):
            pts[j]=(pts[j][0],min(pts[j][1],pts[j+1][1]))
    return grids

def capacity(grids,H,limit=LIMIT,trace=None):
    f=[0]
    R=10**18
    g=584962500721156182
    assert R*(E-1)<g and R<X
    for t in range(1,limit+1):
        choices=[]
        for r in range(1,min(t,5)+1):
            i=t-r
            y=(H-i)*R+g*f[i]+i
            if r==1:
                b=y//R
                n=0
            else:
                pts=grids[r]
                j=bisect_left(pts,(-(-y//R),0))
                if j==len(pts): continue
                n,b=pts[j]
            choices.append((f[i]+b,r,n))
        total,r,n=min(choices)
        f.append(total)
        if trace is not None: trace.append((r,n))
    # cap every shorter length too
    for i in range(1,len(f)):
        f[i]=max(f[i],f[i-1])
    return f

def bounds(data):
    pts=prepare(data)
    return [(H,capacity(pts,H)) for H in [*range(72,101),110,120,140,160,190,220]]

def ranks(fs,M,k):
    # Row j-1 is h with n_(j) >= 2^h if j<=m. Use zero charge for absent ranks.
    hs=[71]*M
    for h,f in fs:
        for j in range(1,M+1):
            if f[M-j+1]+(j-1)*f[M//2]<k:
                hs[j-1]=h
    return hs

def assess(fs,M,verbose=False):
    ok=True
    for a,b,lower in ranges:
        hs=ranks(fs,M,a)
        upper=sum(F(1,1<<h) for h in hs)
        if verbose:
            print(a,b, 'Lambda*X >= %.10g, <= %.10g'%(lower*X,upper*X),
                  ' '.join(f'{len(list(it))}x{h}' for h,it in groupby(hs)),
                  'closed' if upper<lower else 'unresolved')
        ok &= upper<lower
    return ok

def frontier(data):
    fs=bounds(data)
    M=max(m for m in range(90,LIMIT+1) if assess(fs,m))
    print('Excluded through',M)
    assess(fs,M,True)
    print('Next m',M+1)
    assess(fs,M+1,True)
    return M

def extended(z,records):
    z=z.copy()
    for r,n in records:
        z[r,n]=min(n,z.get((r,n),n))
    return z

def cycle_checks():
    rows={}
    for row in open('cycle.txt'):
        label,r,n,c,j=row.split()
        assert label=='cycle' and int(c)>0
        rows[int(r),int(n)]=int(c),int(j)
    return rows

if __name__=='__main__':
    assert __debug__
    z=load()
    lean={tuple(map(int,l.split()[:2])) for l in open('lean.txt')}
    checks=cycle_checks()
    for name,pts in [
        ('Alick grid',{k:b for k,b in z.items() if k in lean and k[0]==2 and k[1]<=23446}),
        ('Marshall Lean grid',{k:b for k,b in z.items() if k in lean}),
        ('extended two and three',{k:b for k,b in z.items() if k[0]<=3}),
        ('all unconditional rises',z),
        ('cycle-specific four',extended(z,[k for k in checks if k[0]==4])),
        ('all checks',extended(z,checks))]:
        print(name)
        frontier(pts)
