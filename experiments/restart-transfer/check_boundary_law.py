"""Finite checks for BoundaryLaw. Use actual coalescing walks on an even grid."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt


def pfaffian(a):
    n = len(a)
    assert n % 2 == 0

    @lru_cache(None)
    def recur(indices):
        if not indices:
            return F(1)
        i = indices[0]
        return sum((-1)**(j-1)*a[i][indices[j]]*recur(indices[1:j]+indices[j+1:])
                   for j in range(1,len(indices)))
    return recur(tuple(range(n)))


def walk(n, steps):
    # Once two walks meet they use the same increment. Parity prevents crossings.
    law = {tuple(2*i for i in range(n+1)): F(1)}
    for _ in range(steps):
        out = defaultdict(F)
        for state, mass in law.items():
            support = sorted(set(state))
            weight = mass/(1 << len(support))
            for inc in product((-1,1), repeat=len(support)):
                step = dict(zip(support,inc))
                new = tuple(x+step[x] for x in state)
                assert all(x <= y for x,y in zip(new,new[1:]))
                out[new] += weight
        law = out
    mask = defaultdict(F)
    for state, mass in law.items():
        mask[tuple(i for i in range(n) if state[i] != state[i+1])] += mass
    assert sum(mask.values()) == 1
    return mask


@lru_cache(None)
def meet(gap, steps):
    assert gap >= 0
    if gap == 0:
        return F(1)
    if steps == 0:
        return F(0)
    return (meet(gap-1,steps-1)+2*meet(gap,steps-1)+meet(gap+1,steps-1))/4


def test(n, t):
    law = walk(n,t)
    occ = {}
    for bits in product((0,1),repeat=n):
        points = tuple(i for i,b in enumerate(bits) if b)
        ends = tuple(x for j in points for x in (j,j+1))
        length = len(ends)
        a = [[F(0)]*length for _ in ends]
        k = [[F(0)]*length for _ in ends]
        for i in range(length):
            for j in range(i+1,length):
                a[i][j] = meet(ends[j]-ends[i],t)
                a[j][i] = -a[i][j]
        empty = sum(p for event,p in law.items() if not set(event).intersection(points))
        assert pfaffian(a) == empty
        # Scale the grid to physical step 2. These are the finite-difference blocks.
        for i,x in enumerate(points):
            k[2*i][2*i+1] = (1-meet(1,t))/2
            for j,y in enumerate(points):
                if i >= j:
                    continue
                d = y-x
                v = meet(d,t)
                k[2*i][2*j] = v
                k[2*i][2*j+1] = (v-meet(d+1,t))/2
                k[2*i+1][2*j] = (v-meet(d-1,t))/2
                k[2*i+1][2*j+1] = (2*v-meet(d+1,t)-meet(d-1,t))/4
        for i in range(length):
            for j in range(i+1,length):
                k[j][i] = -k[i][j]
        value = sum(p for event,p in law.items() if set(points).issubset(event))
        assert pfaffian(k)*2**len(points) == value
        occ[points] = value
    for z in (F(1,10),F(1,2),F(9,10)):
        cells = sum(p*z**(1+len(ev)) for ev,p in law.items())
        series = sum((z-1)**len(ev)*p for ev,p in occ.items())
        assert cells == z*series
    return len(occ)


def minimum_rate():
    # Bound zeta(3/2)/(2 sqrt(pi)) by a finite sum and the two integral tails.
    scale = 10**10
    terms = 4096
    lower = sum(F(isqrt(scale**2//(k**3)),scale) for k in range(1,terms+1))
    high = lower+F(terms,scale)+F(2,64)
    lower += F(2*scale,isqrt(scale**2*(terms+1))+1)
    assert 4*F('.7369')**2*F('3.14160') < lower**2
    assert high**2 < 4*F('.7370')**2*F('3.14159')
    return '(.7369, .7370)'


if __name__ == "__main__":
    count = sum(test(n,t) for n in range(1,6) for t in range(5))
    print('joint occupancy and empty-event checks', count, 'minimum rate', minimum_rate())
