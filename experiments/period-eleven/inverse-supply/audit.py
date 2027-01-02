"""Independent compact-interval check of W16383 section 4."""
from fractions import Fraction as Q
from collections import Counter


def laws():
    K, horizon = 13, 20
    assert 2**(horizon+1) > 3**K
    mod = 3**K
    gains = sorted({Q(1)} | {Q(3**a,2**n) for a in range(1,K+1)
                            for n in range(a,horizon+1) if 3**a > 2**n})
    assert len(gains)<256
    index = {(n,a):gains.index(max(Q(1),Q(3**a,2**n))) for n in range(1,horizon+1)
             for a in range(1,min(n,K)+1)}
    # All maximal-gain prefixes, grouped by gain before filling trit classes.
    seen = [set() for _ in gains]
    Z = Counter()
    inv = [pow(2,-n,mod) for n in range(horizon+1)]
    def visit(n,a,x,peak):
        if n == horizon or a == K:
            Z[gains[peak]] += 3**a * 4**(horizon-n)
            return
        visit(n+1,a,x,peak)
        y = (x + 3**a*inv[n+1])%mod
        i = index[n+1,a+1]
        if i > peak:
            seen[i].add(y%(3**(a+1)))
        visit(n+1,a+1,y,max(i,peak))
    visit(0,0,0,0)
    assert sum(Z.values())==4**horizon
    M = bytearray(mod)
    for i,roots in enumerate(seen):
        stride = gains[i].numerator
        for x in roots:
            M[x::stride]=bytes([i])*(mod//stride)
    return ({gains[i]:Q(n,mod) for i,n in Counter(M).items()},
            {v:Q(n,4**horizon) for v,n in Z.items()})


def main():
    m,z = laws()
    lo,hi=Q(68,75),Q(34,25)
    points={lo,hi}
    for v in m.keys()|z.keys():
        points.update(w for w in (v,v/2) if lo<w<hi)
    grid=sorted(points)
    best=Q(0)
    for l,r in zip(grid,grid[1:]):
        t=(l+r)/2
        a=b=c=Q(0)
        for v,p in m.items():
            if v>=2*t:
                a+=p
            elif v>=t:
                a-=p
                b+=p*v
        for v,p in z.items():
            if v<=t:
                c+=p/2
            elif v<2*t:
                b+=p/v
                c-=p/2
        for u in [l,r]+([-b/(2*a)] if a<0 and l<-b/(2*a)<r else []):
            value=(a*u+b)*u+c
            if value>best:
                best,where=value,u
    assert best==Q(69554795937835763453,205426954327818240000) and where==lo
    assert (1+Q(1,2**20))**2*best+Q(1,2**20)<Q(339,1000)
    assert ((1+Q(1,2**20))**2*best+Q(1,2**20))*Q(37,40)<Q(3132,10000)
    print('W16383 compact-interval audit', len(grid)-1, 'pieces, maximum',best,'at',where)


if __name__=='__main__':
    assert __debug__
    main()
