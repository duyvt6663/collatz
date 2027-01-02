"""Check two extra-rank square estimates using primitive representative families."""
from fractions import Fraction as F
from itertools import combinations

assert __debug__

def sibling(a,n):
    return (2**n)*a+(2**(n+n%2)-1)//3

def representative(a):
    q=a+1
    while q%2==0:
        q=3*(q//2)
    return q%4==3

def exact(a,d,s):
    # Reverse d odd gaps, including the last even tail of each gap.
    for n in range(s-d+1):
        for cut in combinations(range(1,s-n),d-1):
            y=sibling(a,n)
            last=0
            for j in (*cut,s-n):
                z=2**(j-last)*y-1
                if z%3:break
                y=z//3
                last=j
            else:
                yield y

def walk(x,n):
    r=0
    for _ in range(n):
        r+=x%2
        x=(3*x+1)//2 if x%2 else x//2
    return x,r

replays=0
for d in (1,2):
    mod=3**d
    sigma=2*d+1
    all_counts=[]
    for c in range(mod):
        a=next(x for x in range(1,1000,2) if x%mod==c and representative(x))
        counts=[]
        seen=set()
        for s in range(sigma+5):
            for y in exact(a,d,s):
                assert y not in seen and y%2==1
                seen.add(y)
                x,r=walk(a,64)
                assert walk(y,64+s)==(x,r+d)
                replays+=1
            counts.append(len(seen))
        all_counts.append(counts)
    cum_min=[min(row[sigma+r] for row in all_counts) for r in range(5)]
    exact_min=[min(row[sigma+r]-row[sigma+r-1] for row in all_counts) for r in range(5)]
    print(d,cum_min,exact_min)
    assert all(cum_min[r]>=2*r+1 for r in range(5))
    assert min(exact_min[3:5])>=2
    assert 2**sigma*(128+1)<4*mod*128

for d in range(1,7):
    assert F(3**d,2**((3**d).bit_length()))*(1+F(1,3*128))**d < 1
print(f"{replays} exact integer path checks passed")
