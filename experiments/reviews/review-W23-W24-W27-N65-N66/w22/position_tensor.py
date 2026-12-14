"""Exact arithmetic for conditional readout bounds and signed controls."""
from fractions import Fraction as F
from itertools import product
from math import gcd

B = 2075 << 60
WIDTH = 1 << 32
START = 3517347690354921331707+(1<<70)
ROWS = [(114208327604,72057431991,1),(217976794617,137528045312,6)]


def logs(x):
    t = F(x-1,x+1)
    lo = 2*sum(t**i/i for i in range(1,140,2))
    return lo, lo+2*t**141/(141*(1-t*t))


def certificate():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert 63*B < min(2*3**48,2**77)
    assert 64*B <= WIDTH*2**46
    l2,u2 = logs(2)
    l3,u3 = logs(3)
    result = []
    for p,q,tmax in ROWS:
        assert gcd(p,q)==1
        lo,hi = p*l2-q*u3,p*u2-q*l3
        margin = l2-F(q*WIDTH,B)
        assert lo>0 and q*hi < margin and tmax*q*hi < 2*margin
        lower = (64*3*B*lo-q)/63
        upper = (64*3*B*hi-q)/63
        assert lower//1 == upper//1 and lower>0
        result.append(lower//1 + 1)
    return result


def advance(x,sign):
    y = 3*x+sign
    a = (y & -y).bit_length()-1
    return y>>a,a


def past_residue(word,sign):
    s = c = 0
    for a in word:
        c = 3*c+(1<<s)
        s += a
    m = 3**len(word)
    return (sign*c*pow(2,-s,m))%m


def future_residue(bits,sign):
    # After j shortcut steps the numerator is b*x+c over 2**j.
    b,c = 1,0
    for j,odd in enumerate(bits):
        if odd:
            b,c = 3*b,3*c+sign*(1<<j)
    m = 1<<len(bits)
    return (-c*pow(b,-1,m))%m


def twin():
    return B+(-START-B)%(1<<70)+(1<<70)


def observe(start,sign):
    # Supply an actual 48-step odd history for the first recorded input.
    x = start
    past = []
    for _ in range(48):
        for a in range(1,7):
            z,r = divmod((x<<a)-sign,3)
            if r==0 and z>0 and z%3:
                assert advance(z,sign)==(x,a)
                past.append(a)
                x=z
                break
        else:
            raise ArithmeticError("no predecessor")
    past.reverse()
    seen = {}
    states = []
    P,Fut,Z = set(),set(),set()
    x = start
    while x not in seen:
        assert len(states)<10000
        seen[x] = len(states)
        states.append(x)
        if B<=x<64*B:
            A = past_residue(past[-48:],sign)
            bits = []
            y=x
            for _ in range(77):
                bits.append(y%2)
                y=(3*y+sign)//2 if y%2 else y//2
            C = future_residue(bits,sign)
            assert A==x%3**48 and C==x%2**77
            assert A not in P and C not in Fut
            P.add(A)
            Fut.add(C)
            Z.add(x//WIDTH)
        x,a=advance(x,sign)
        past.append(a)
    return len(P),len(Z),tuple(sorted(states[seen[x]:]))


def triangle(d):
    # A largest equal-squared-length class of base-2d digit vectors.
    m = (2*d)**d
    buckets = {}
    for v in product(range(d),repeat=d):
        value = sum(a*(2*d)**j for j,a in enumerate(v))
        buckets.setdefault(sum(a*a for a in v),[]).append(value)
    A = max(buckets.values(),key=len)
    edges = set(),set(),set()
    for i in range(m):
        for a in A:
            edges[0].add((i,i+a))
            edges[1].add((i+a,i+2*a))
            edges[2].add((i+2*a,i))
    return A,edges


if __name__=='__main__':
    print("Minimum diagonal sizes",certificate())
    for x,sign in [(START,1),(twin(),-1),(5,-1),(17,-1)]:
        print(x,sign,observe(x,sign))
    for d in (2,3,4):
        A,edges=triangle(d)
        print("d, progression-free size, diagonal",d,len(A),len(edges[0]))
