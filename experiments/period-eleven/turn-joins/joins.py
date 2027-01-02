"""Exact first-join partition and rank tests on ordinary positive trajectories."""
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict

assert __debug__

def step(x):
    return (3*x+1)//2 if x%2 else x//2

@lru_cache(None)
def path(x):
    out=[]
    a=0
    while a<=65:
        out.append((x,a))
        a+=x%2
        x=step(x)
    return out

def check(p,limit):
    P=path(p)
    E=((p+1)&-(p+1)).bit_length()+1
    d=next(i for i,(y,_) in enumerate(P) if y in (1,2))
    stop=min(d+50,len(P)-1)
    odd=range(1,limit+1,2)
    first={}
    visits=defaultdict(list)
    labels={z:j for j,z in enumerate(P[:stop+1])}
    for w in odd:
        for s,pair in enumerate(path(w)):
            visits[pair].append((s,w))
            if w not in first and pair in labels:
                first[w]=(labels[pair],s)
    dates=defaultdict(list)
    for w,(j,s) in first.items():
        if j>E:
            dates[j].append((s,w))
    totals=[0,0,0]
    for j,group in dates.items():
        R,v=min(group)
        assert R>0
        V=path(v)
        tree={w:s+1 for s,w in visits[V[R-1]]}
        assert tree=={w:s for s,w in group}
        fresh={}
        for i in range(R):
            for s,w in visits[V[i]]:
                assert s>=i
                fresh.setdefault(w,(i,s))
                assert tree[w]==s+R-i
        assert set(fresh)==set(tree)
        assert sum(Q(4)**(j-s) for s,w in group)==Q(4)**(j-R)*sum(Q(4)**(i-s) for i,s in fresh.values())
        totals[0]+=len(group)
        if j-2<=max(d,E):
            continue
        for i,(y,b) in enumerate(V[:R]):
            for k in range(1,min(b,(j-max(d,E)-1)//2)+1):
                for s,w in visits[(y,b-k)]:
                    assert first[w]==(j-2*k,s+R-i)
                    totals[1]+=1
        B=(j-max(d,E)-1)//2
        early=j-2*B
        transient={y for y,b in V[:R] if b<=B and y%2}
        for s,w in visits[P[early]]:
            if s and path(w)[s-1][0]==P[early-1][0]:
                assert all(u not in transient for u,_ in path(w))
                totals[2]+=1
    return totals

counts=[check(p,4095) for p in (7,11,19,27,495)]
print("First joins, shifted replacements, separate old paths", *map(sum,zip(*counts)))
assert Q('1.660')*Q('.26982744') < Q('.44792')
assert Q(5,2)*Q(3,4)**3 < 2
assert (Q(27,16)+Q(19,16*2000))**3<9
assert Q(166,100)==Q(83,50)
