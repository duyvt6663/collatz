"""Exhaustive reduced-endpoint, signed-grid and finite deficit controls."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from subprocess import check_output

n, cap, B = 16, 7, 2619
P, K, D, Q = 3**n, 2**20, 2**44, 2**20
assert 31+F(n+1,D) < F(K*(B-1),2*P) < F(K*B,2*P) < 32
assert 128*B < 2*P

def forward(x, sign):
    return (3*x+sign)//2 if x%2 else x//2

def endpoints(sign):
    # Inspect *every* odd y in the charge interval. At most one of the
    # gaps 1 and 2 works at each step, since 2 has order 2 mod 3.
    valid = {}
    for y in range(B|1,128*B,2):
        x = y
        word = []
        for _ in range(n):
            if x%3 == 0:
                break
            g = 1 if (2*x-sign)%3 == 0 else 2
            z = ((x<<g)-sign)//3
            assert z>0 and z%2
            a = forward(z,sign)
            if g==2:
                assert a%2==0
                a = forward(a,sign)
            assert a==x
            word.append(g)
            x=z
        else:
            if word.count(1)<=cap:
                valid[tuple(word)] = (x,y)
    return valid

def brute(sign, cut, valid):
    groups = defaultdict(lambda:[0,0,0,0])
    hits=wrap=checked=positive=wrong_sign=wrong_wrap=0
    rotation=None
    proj = lambda r: (r%P)*(K*D)//P
    for word in product((1,2),repeat=n):
        k = word.count(1)
        if k>cap:
            continue
        total = 0
        parts = [proj(P//2)]
        residue = P//2
        for i,g in enumerate(word):
            total+=g
            r = sign*3**i*pow(2,-1-total,P)
            parts.append(proj(r))
            residue+=r
        j=0
        while j+word[:j].count(1)<cut:
            j+=1
        group = groups[j,word[:j].count(1)]
        group[0]+=1
        u,v=sum(parts[:j+1]),-sum(parts[j+1:])
        a,b=(u//D)%K,(v//D)%K
        e=(a-b)%K
        y=2*(residue%P)+1
        err=F(K*(y-1),2*P)-e
        err=(err+1)%K-1
        assert -1<err<1+F(n+1,D)
        wrong_sign+=e!=(u//D+(-v)//D)%K
        prices=[0,0]
        c=[F(1,2),F(3,4),1][min(2,cap-k)]
        if 31<=e<=4096:
            hits+=1
            group[3]+=1
            wrap+=a<b
            w=min(Q,-((-32*c*Q)//(e-1)))
            prices=[max(0,w-r) for r in (8192,14336)]
            if rotation is None and prices[1]>0:
                rotation=K-1-b
            if rotation is not None:
                wrong_wrap+=((a+rotation)%K<(b+rotation)%K and prices[0]>0)
            group[1]+=prices[0]
            group[2]+=prices[1]
        assert (B<=y<128*B)==(word in valid)
        if word in valid:
            x,actual=valid[word]
            assert y==actual and 31<=e<=4096
            checked+=1
            if sign==1:
                # 2^(2n-cap-1) gives coefficient 2^(k-cap-1).
                rho=F(2**(2*n-cap-1),P)
                for val,penalty in zip(prices,(8192,14336)):
                    raw=F(B,y)-rho*F(B,x)-F(penalty,Q)
                    assert max(0,raw)<=F(val,Q)
                    positive+=raw>0
    exe=47 if cut==11 else 46
    rows=check_output([f'scratch/cut{exe}',str(sign)],text=True).splitlines()
    assert wrong_wrap>0
    # Verify that both shifted and unshifted binaries give the same groups.
    shifted=check_output([f'scratch/cut{exe}',str(sign),str(rotation)],text=True).splitlines()
    assert sorted(shifted)==sorted(rows)
    reported={}
    for row in rows[:-1]:
        j,k,l,r,p,q,h=map(int,row.split())
        reported[j,k]=[l*r,p,q,h]
    assert len(reported)==len(rows)-1 and reported==groups,(reported,dict(groups))
    sums=list(map(sum,zip(*groups.values())))
    assert sums==list(map(int,rows[-1].split()[1:]))
    assert checked==len(valid)>0 and wrong_sign>0
    print('sign',sign,'cut',cut,'words, prices, hits',sums,'actual',checked,
          'positive charges across prices',positive,'wrap hits',wrap,
          'rotation',rotation,'forced first-price wraps',wrong_wrap,'wrong floor changes',wrong_sign)

def deficits(sign):
    # Complete reverse trees, retaining the winning starts at each depth.
    # Date checks include runs at either boundary and paths with repetitions.
    counts=[0]*6
    for seed in range(1,4097):
        path=[seed]
        steps=18
        for _ in range(steps):
            path.append(forward(path[-1],sign))
        ancestors={path[-1]:0}
        deficit=[0]*(steps+1)
        best=[None]*(steps+1)
        winners=[None]*(steps+1)
        for i in range(steps,-1,-1):
            best[i]=max(ancestors.values())
            winners[i]={x for x,r in ancestors.items() if r==best[i]}
            deficit[i]=best[i]-ancestors[path[i]]
            if i:
                odd={(2*x-sign)//3:r+1 for x,r in ancestors.items() if (2*x-sign)%3==0}
                ancestors={2*x:r for x,r in ancestors.items()} | odd
        t=0
        for i,x in enumerate(path[:-1]):
            d=deficit[i]
            assert d>=0 and abs(d-deficit[i+1])<=1
            if d<3:
                counts[d]+=1
            if i>=2 and path[i-2]%2 and path[i-1]%2==0 and x%2==0:
                z=path[i+1]
                alt=(2*z-sign)//3
                assert alt%2 and forward(alt,sign)==z and d>=1
                counts[3]+=1
            if d==0 and deficit[i+1]:
                t+=1
                assert x%2 and x in winners[i] and best[i]==best[i+1]
                assert all(2*y in winners[i] for y in winners[i+1])
        counts[4]+=t
        assert t<=deficit.count(1)
        for flag in [False,True]:
            assert sum((bool(d)==flag and (i==0 or bool(deficit[i-1])!=flag))
                       for i,d in enumerate(deficit[:-1]))<=t+1
        # Scale the spacing window down to 5 to see multiple gaps.
        i=0
        while i<steps:
            if deficit[i] in (1,2):
                counts[5]+=1
                i+=5
            else:
                j=i
                while i<steps and deficit[i] not in (1,2):
                    i+=1
                assert all((d==0)==(deficit[j]==0) for d in deficit[j:i])
    print('sign',sign,'dates d0,d1,d2, immediate gains, transitions, 5-spaced',counts)

for sign in (1,-1):
    actual=endpoints(sign)
    for cut in (11,10):
        brute(sign,cut,actual)
    deficits(sign)
for seed,period in [(1,1),(5,3),(17,11)]:
    x=seed
    cycle=[]
    while x not in cycle:
        cycle.append(x)
        x=forward(x,-1)
    assert x==seed and len(cycle)==period and 3**sum(v%2 for v in cycle)>2**period
    print('minus cycle',cycle)
