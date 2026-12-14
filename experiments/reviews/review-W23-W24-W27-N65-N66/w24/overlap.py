"""Sliding phase budgets for W19, using rational endpoints throughout."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import factorial
UNIT = 2**60
# left numerator, denominator, right numerator, denominator, n, T, first cap, cutoff
ROWS = [(103768467013,65470613321,114208327604,72057431991,41,595,3781,2331),
        (1193652440098,753110839881,217976794617,137528045312,44,609,44247,27470)]


def logs(x):
    t = F(x-1,x+1)
    low = 2*sum(t**j/j for j in range(1,140,2))
    return low, low + 2*t**141/(141*(1-t*t))


def cells(p,q,n):
    cuts = sorted({-j*p%q for j in range(n+1)})+[q]
    return zip(cuts,cuts[1:])

S=512
MAX=2624


def potential():
    phi=[0]
    while phi[-1]<MAX:
        h=len(phi)
        phi.append(min(MAX,phi[-1]+(S//2)*(2**h-1)//2**h))
    return phi


@cache
def floor_cost(r,q,h,n):
    # Lower bound on n*S times the loss at the right endpoint.
    x=F(69315*r,100000*q)
    poly=sum((-x)**k/factorial(k) for k in range(10))
    return int(n*S*max(F(1,2),poly)*(1-F(1,2**h)))


def parts(p,q,n):
    return sorted({j*p%q for j in range(-n,n+1)})+[q]


def allocate(p,q,n,share):
    cuts=parts(p,q,n)
    end=cuts[1:]
    ranges={}
    fees={}
    for z,w in cells(p,q,n):
        for j in range(1,n+1):
            l=(z+j*p)%q
            r=l+w-z
            ranges[z,j]=[b for b in end if l<b<=r]
            fees[z,j]=[floor_cost(r,q,h,1) for h in range(len(potential())+n)]
    if share:
        for h in range(1,9):
            room={b:floor_cost(b,q,h,n) for b in end}
            for key,interval in ranges.items():
                for b in interval:
                    room[b]-=fees[key][h]
            # Small intervals first. Ties use cell order, then step number.
            for key,interval in sorted(ranges.items(),key=lambda row:len(row[1])):
                inc=min(room[b] for b in interval)
                assert inc>=0
                fees[key][h]+=inc
                for b in interval:
                    room[b]-=inc
    return fees


def audit(p,q,n,fees):
    left=[z for z,w in cells(p,q,n)]
    cuts=parts(p,q,n)
    for l,r in zip(cuts,cuts[1:]):
        keys=[]
        for j in range(1,n+1):
            start=(l-j*p)%q
            assert start+r-l<=q
            z=max(v for v in left if v<=start)
            assert not any(start<v<start+r-l for v in left)
            keys.append((z,j))
        for h in range(len(potential())+n):
            assert sum(fees[key][h] for key in keys)<=floor_cost(r,q,h,n)


@cache
def forbidden(n,k):
    # All binary patterns with <=1 high in some k consecutive positions.
    out=set()
    for i in range(n-k+1):
        rest=[j for j in range(n) if not i<=j<i+k]
        for size in range(len(rest)+1):
            for J in combinations(rest,size):
                out.add(J)
                for h in range(i,i+k):
                    out.add(tuple(sorted(J+(h,))))
    return out


def counts(z,w,p,q,n,cap,fees):
    phi=potential()
    start=len(phi)-1
    phi+=[MAX]*n
    paths={(h,0):1 for h in range(start)}
    f=0
    rises=set()
    for j in range(1,n+1):
        prev=f
        f=(z+j*p)//q
        d=f-prev
        assert d in (1,2)
        if d==2:rises.add(j-1)
        price=[a-b for a,b in zip(fees[z,j],phi)]
        nxt=defaultdict(int)
        for (h,c),v in paths.items():
            for H in range(h+d):
                cost=c+phi[h]+price[H]
                assert cost>=c
                if cost<MAX:nxt[H,cost]+=v
        paths=nxt
    W=cap*UNIT*(69315*(w-z)*(100000*q*q+69315*w*q+30685*w*w)+120000000000*q*q)//(10**10*q**3)
    def slots(H):
        assert f-H+1>=0
        m=1+(W>>(f-H+1))
        return m-m//3
    hist=[0]*MAX
    for (H,c),v in paths.items():
        hist[c]+=slots(H)*v
    # Delete only binary paths from height 0. Other impossible paths can stay.
    trimmed=hist.copy()
    for J in forbidden(n,n-3):
        if any(i not in rises and i-1 not in J for i in J):
            continue
        H=int(n-1 in J)
        c=sum(fees[z,i+1][1] for i in J)-phi[H]
        if c<MAX:
            trimmed[c]-=slots(H)
            assert trimmed[c]>=0
    return hist,trimmed


def fill(hist,size):
    left=size
    cost=0
    for j,v in enumerate(hist):
        cost+=min(left,v)*j
        left-=min(v,left)
        if not left:break
    return cost+left*MAX


def measure(p,q,n,cap,share,counter=counts):
    fees=allocate(p,q,n,share)
    audit(p,q,n,fees)
    sums=[0,0]
    for z,w in cells(p,q,n):
        for idx,hist in enumerate(counter(z,w,p,q,n,cap,fees)):
            sums[idx]+=fill(hist,w-z)
    return sums


def limit(p,q,n,total):
    l,u=logs(2)
    l3,u3=logs(3)
    eta=p*u-q*l3+F(q,3*2075*UNIT-1)
    assert 4*q*eta<12 and S*n//4>=2*MAX
    loss=F(total-2*n*MAX,q*n*S)
    mean=(1/(2*l)+F(1,q)-loss)/(1-2*eta)
    return q*mean/(3*UNIT*(p*l-q*u3))


def verify(row,goal,sums):
    a,b,p,q,n,T,cap,C=row
    assert 2075<=goal<=C<=cap
    l,u=logs(2)
    m,v=logs(3)
    assert u<F(69315,100000)
    assert p*b-a*q==1 and a*u<b*m and p*l>q*v
    assert (p+a-1)*u<(q+b)*m
    assert (F(p,q)+F(1,q*(q+b)))*l-v>F(1,3*goal*UNIT)
    assert all(goal-1<limit(p,q,n,x)<goal for x in sums)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for a,b,p,q,n,T,cap,C in ROWS:
        for share in (False,True):
            sums=measure(p,q,n,C,share)
            if share:verify((a,b,p,q,n,T,cap,C),2325 if n==41 else 27402,sums)
            print(n,share,sums,[float(limit(p,q,n,x)) for x in sums],flush=True)
