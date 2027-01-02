"""Exact checks on convergent integer orbits. No assumption of a C22 cap."""
from fractions import Fraction as F
from functools import lru_cache

def step(n):
    return (3*n+1)//2 if n%2 else n//2

def strip(n):
    while n%2 == 0:
        n //= 2
    return n

def vtwo(n):
    return (n & -n).bit_length()-1

def reference(p):
    y, a = p, 0
    seen, path = {}, []
    while y not in seen:
        seen[y] = len(path)
        path.append((y,a))
        a += y%2
        y = step(y)
    d = seen[y]
    L = len(path)-d
    K = a-path[d][1]
    for _ in range(9*L+1):
        path.append((y,a))
        a += y%2
        y = step(y)
    return d,L,K,path

def check(p):
    E = vtwo(p+1)+2
    d,L,K,path = reference(p)
    D = max(d,E)
    table = {pair:j for j,pair in enumerate(path)}
    @lru_cache(None)
    def contact(x):
        y = x
        rank = r = 0
        while rank <= path[-1][1]:
            j = table.get((y,rank))
            if j is not None:
                return j,r-j
            rank += y%2
            r += 1
            y = step(y)
        return None
    actual, predicted = set(), set()
    labels = {}
    for v in range(1,4096,2):
        c = contact(v)
        if c is not None:
            j,lag = c
            if j > E:
                y,a = path[j]
                labels[v] = (F(2**j*y,p*3**a),lag)
            if j > D+L:
                actual.add((v,j,lag))
        u, age = v, 0
        for _ in range(K):
            s = vtwo(3*u+1)
            age += s
            u = strip(3*u+1)
        assert u%3
        b = contact(u)
        if b is not None and D < b[0] < len(path)-L:
            predicted.add((v,b[0]+L,b[1]+age-L))
    assert actual == predicted and actual
    # Verify the simultaneous disjoint orders for a finite set of dates.
    for a in [F(1),F(5,4),F(3,2),F(7,4)]:
        for i in range(6):
            union = set()
            for q in range(12):
                layer = []
                for v,(h,lag) in labels.items():
                    if h<=a*2**q and lag<=i-q:
                        x = (2**(i-q-lag))*v
                        c = contact(x)
                        # The doubled start may have an earlier first contact.
                        assert x <= a*p*2**i and c is not None and c[1]==i-q
                        layer.append(x)
                assert len(set(layer)) == len(layer) and union.isdisjoint(layer)
                union.update(layer)
    # Group equal heights first, then check the integral against its double sum.
    jumps = {}
    for h,lag in labels.values():
        jumps[h] = jumps.get(h,0)+F(4)**(-lag)
    hs = sorted(jumps)
    accum = integral4 = 0
    for n,h in enumerate(hs):
        accum += jumps[h]
        integral4 += accum**2*(h**-4-(hs[n+1]**-4 if n+1<len(hs) else 0))
    assert integral4 == sum(jumps[x]*jumps[y]/max(x,y)**4 for x in hs for y in hs)
    print(f"p={p} entry={d} period=({L},{K}) later={len(labels)} transferred={len(actual)}")
    return len(actual)

assert __debug__
tot = sum(check(p) for p in (7,11,19,27))
assert F(12599,10000)**3 < 2
assert F(707107,10**6)**2 > F(1,2)
bound = F(9,32)/F(12599,10000)/(1-F(707107,10**6))**2
assert bound < F(2603,1000)
print(f"{tot} transferred pairs checked, integral constant < 2.603")

# First negative-lag example goes through the ordinary cycle.
def labels(p,limit):
    a=0
    out=[]
    for _ in range(limit+1):
        out.append((p,a))
        a+=p%2
        p=step(p)
    return out

left=labels(495,88)
right=labels(639,85)
assert left[88]==right[83]==(2,47) and right[-1][1]>47
assert set(left[:88]).isdisjoint(right)
assert left.index(next(z for z in left if z[0]==2))==62
assert F('1.0696')**39<16
assert F('0.26982744')*F('1.687')<F('.45520')
assert F('0.26982744')*F('1.577')<F('.42552')
assert 18*128*1000<3*(2**128-1)
assert 2*128+1 < 3*128 and (2*128+1)**3 < 9*128**3
print("495 and 639 first agree at ages 88 and 83, rank 47")
print("Conditional price thresholds 0.45520 and 0.42552 checked")
