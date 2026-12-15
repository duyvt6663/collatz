"""Exact verification of the odd-edge certificate. Python 3.10+, no packages."""
from fractions import Fraction as F
from collections import Counter

P = '1101101101101011011011010110110101101'
Q = '11111111111011100011111001100001100'
X0 = 128776921083
U0 = 96582690815
H0 = 176419688953
Z0 = 264629533430


def step(v):
    return (3*v+1)//2 if v%2 else v//2


def trace(v, n):
    a = [v]
    for _ in range(n):
        a.append(step(a[-1]))
    return a


def word(path):
    return ''.join(str(x%2) for x in path[:-1])


def check_base():
    p, q = trace(X0,37), trace(U0,35)
    assert word(p)==P and word(q)==Q and '00' not in P
    assert p[-2:]==[H0,Z0] and q[-1]==Z0 and 4*U0==3*X0+11
    assert P.count('1')==24 and Q.count('1')==23
    assert min(F(3**P[:i].count('1'),2**i) for i in range(1,38))==F(9,8)
    for t in (1,7,91):
        x = X0+2**37*t
        assert trace(x,37)[-2:]==[H0+2*3**23*t,Z0+3**24*t]
        assert trace((3*x+11)//4,35)[-1]==Z0+3**24*t
    assert (H0*2**36-3**23*X0)==470704187767
    print('base and lifts OK')


def z_check():
    stats=Counter()
    m0=F(3**24,2**37)
    def visit(v,s,h,m,r):
        stats['visits']+=1
        assert 0<r<=7*m and m>=1 and h<24
        if s==34 or (r+1)*2**(34-s)>8*3**(34-s) or v%3==0:
            return
        assert h<24
        visit(2*v,s+1,h,2*m,2*r)
        if v%3==2:
            visit((2*v-1)//3,s+1,h+1,2*m/3,(2*r-1)/3)
    visit(Z0,0,0,m0,Z0-m0*(X0-1))
    print('Z nodes',stats['visits'])


def h_check():
    # m is the coefficient of X-1, r is the value at X=1.
    m0=F(3**23,2**36)
    r0=H0-m0*(X0-1)
    assert 0<r0<6*m0
    rows=[]
    stats=Counter()
    def visit(v,s,h,m,r):
        stats['visits']+=1
        assert m>=1 and r>0 and r<=6*m
        if h==23:
            assert r.denominator==1
            if r<=8:
                rows.append((s,int(r),int(m)))
            return
        if (r+1)*2**(23-h)>9*3**(23-h):
            return
        if v%3==0:
            return
        visit(2*v,s+1,h,2*m,2*r)
        if v%3==2:
            visit((2*v-1)//3,s+1,h+1,2*m/3,(2*r-1)/3)
    visit(H0,0,0,m0,r0)
    assert sorted(rows)==[(36,1,1),(37,3,2),(38,5,4)]
    print('H nodes',stats['visits'],'small cuts',sorted(rows))


if __name__=='__main__':
    check_base()
    z_check()
    h_check()
