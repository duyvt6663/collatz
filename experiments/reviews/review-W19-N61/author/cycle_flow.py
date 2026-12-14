"""Check the two conditional period bounds with rational arithmetic."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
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


@cache
def weight(r,q):
    assert 0 < r <= q
    x = F(69315*r,100000*q)
    return max(64*65536,int(128*65536*sum((-x)**i/factorial(i) for i in range(6))))


def forward(z,w,p,q,n,T,cap,indicator=False):
    phi = [0]
    while phi[-1] < T:
        H = len(phi)
        phi.append(min(T,phi[-1]+(1 if indicator else 64*(2**H-1)//2**H)))
    assert (1 if indicator else 32)*n >= 2*T
    states = {(h,0):1 for h in range(len(phi)-1)}
    phi += [T]*n
    f = 0
    for j in range(1,n+1):
        prev = f
        f,r = divmod(z+j*p,q)
        d = f-prev
        assert d in (1,2)
        g = weight(r+w-z,q)
        fee = [(int(H>0) if indicator else g*(2**H-1)//(65536*2**H))-v for H,v in enumerate(phi)]
        nxt = defaultdict(int)
        for (h,c),mult in states.items():
            for H in range(h+d):
                new = c+phi[h]+fee[H]
                assert new >= c
                if new < T:
                    nxt[H,new] += mult
        states = nxt
    W = cap*UNIT*(69315*(w-z)*(q+w)+1200000*q)//(100000*q*q)
    total = 0
    for (H,c),mult in states.items():
        assert f-H+1 >= 0
        m = 1 + (W >> (f-H+1))
        total += mult*(T-c)*(m-m//3)
    return total


def verify(counter=forward):
    if not __debug__:
        raise RuntimeError("Assertions required, do not use -O")
    l2,u2 = logs(2)
    l3,u3 = logs(3)
    assert u2 < F(69315,100000)
    for a,b,p,q,n,T,cap,C in ROWS:
        assert C >= 2075 and p*b-a*q == 1
        assert a*u2 < b*l3 and (a+p-1)*u2 < (b+q)*l3
        assert (F(p,q)+F(1,q*(b+q)))*l2-u3 > F(1,3*C*UNIT)
        lo,hi = p*l2-q*u3,p*u2-q*l3
        assert lo > 0
        R = q/(3*lo*UNIT)
        eta = hi+F(q,3*2075*UNIT-1)
        assert 4*q*eta < 12 and R < cap
        assert 6/l2 < 9
        D = sum(counter(z,w,p,q,n,11,cap,True) for z,w in cells(p,q,n))
        low = 1 - F((q-2*n)*11-D,q*n) + F(10,q)
        print("Below twice the reference",D,float(low),flush=True)
        assert low < F(76,100)
        for _ in range(2):
            deficit = sum(counter(z,w,p,q,n,T,cap) for z,w in cells(p,q,n))
            U = F((q-2*n)*T-deficit,q*n*128)
            mean = (1/(2*l2)+F(1,q)-U)/(1-2*eta)
            limit = R*mean
            new = limit//1+1
            print(p,q,cap,deficit,float(U),float(mean),float(limit),new,flush=True)
            assert new < cap
            cap = new
        assert cap <= C
        print("Cutoff",C,"implies shortcut period >=",a+p,flush=True)


if __name__ == '__main__':
    verify()
