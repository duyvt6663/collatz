"""Recount with a generating polynomial of raw costs, reading from the end."""
from fractions import Fraction as F
from itertools import combinations
from overlap import S, MAX, UNIT


def reverse(z,w,p,q,n,cap,fees):
    bits=192
    phi=[0]
    while phi[-1]<MAX:
        phi.append(min(MAX,phi[-1]+int(S*(1-F(1,2**len(phi)))/2)))
    top=len(phi)-2
    phi+=[MAX]*n
    f=[(z+i*p)//q for i in range(n+1)]
    inc=[b-a for a,b in zip(f,f[1:])]
    D=F(69315,100000)
    x=F(w,q)
    width=cap*UNIT*(D*F(w-z,q)*(1+D*x+(1-D)*x*x)+F(12,q))
    def capacity(h):
        m=1+width//2**(f[-1]+1-h)
        return (2*m+2)//3
    # Each path determines a composition of sum at most top+f[-1].
    assert (top+1)*2**(top+f[-1])*(1+int(width)) < 2**bits
    assert top<n
    mask=(1<<(bits*2*MAX))-1
    heights=top+f[-1]-n+1
    rows=[capacity(h)<<(bits*(MAX-phi[h])) for h in range(heights)]
    for j in range(n,0,-1):
        new=[]
        prefix=0
        for H,suffix in enumerate(rows):
            prefix+=(suffix<<(fees[z,j][H]*bits))&mask
            if H>=inc[j-1]-1:
                new.append(prefix)
        rows=new
    assert len(rows)==top+1
    poly=sum(row<<(bits*phi[h]) for h,row in enumerate(rows))
    data=((poly&mask)>>(bits*MAX)).to_bytes(MAX*24,'little')
    hist=[int.from_bytes(data[k:k+24],'little') for k in range(0,len(data),24)]
    trimmed=hist.copy()
    # Check every possible support of up to four high values.
    for count in range(5):
        for active in combinations(range(n),count):
            if count>1 and all(sum(i<=j<i+n-3 for j in active)>1 for i in range(4)):
                continue
            if any(inc[j]==1 and j-1 not in active for j in active):
                continue
            end=int(n-1 in active)
            score=sum(fees[z,j+1][1] for j in active)-phi[end]
            if score<MAX:
                trimmed[score]-=capacity(end)
    return hist,trimmed
