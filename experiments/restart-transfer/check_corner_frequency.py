"""Rational brackets and finite geometry for CornerFrequency.md."""
from fractions import Fraction as F
from itertools import product
from math import factorial


def alternating(x, n=18):
    assert n % 2 == 0
    lo = sum((-1)**k*x(k) for k in range(n))
    return lo, lo+x(n)


def atan(x):
    return alternating(lambda k: x**(2*k+1)/(2*k+1))


def log_bounds(n):
    r = F(n-1,n+1)
    m = 36
    lo = 2*sum(r**(2*i+1)/(2*i+1) for i in range(m))
    return lo, lo+2*r**(2*m+1)/((2*m+1)*(1-r*r))


def gauss(x):
    assert 0 < x < 1
    def term(k):
        return (x*x/2)**k/factorial(k)
    return alternating(term), alternating(lambda k: x*term(k)/(2*k+1))


def constants():
    q0,q1 = atan(F(1,5))
    r0,r1 = atan(F(1,239))
    pi0,pi1 = 16*q0-4*r1, 16*q1-4*r0
    assert F('3.14159') < pi0 < pi1 < F('3.14160')
    l2,h2 = log_bounds(2)
    l3,h3 = log_bounds(3)
    mu0,mu1 = 1-h3/(2*l2), 1-l3/(2*h2)

    def ranges(a,b):
        (el,eh),(il,ih) = gauss(a)
        (fl,fh),(jl,jh) = gauss(b)
        assert el > fh
        return (((il+jl)**2/(2*pi1), (ih+jh)**2/(2*pi0)),
                (4*mu0*(el-fh)**2/pi1, 4*mu1*(eh-fl)**2/pi0),
                (mu0*el**2, mu1*eh**2))

    u0,u1 = F('.62258865'),F('.62258870')
    b = F('.69597395')
    z,x,y = ranges(u1,b)
    assert z[0] > F('.49')**2 and x[1] < F('.02')**2
    assert y[0] > F('.37528289')**2
    z,x,y = ranges(u0,b)
    assert z[1] < F('.49')**2 and x[0] > F('.02')**2
    assert y[1] < F('.37528292')**2
    v0,v1 = F('.69597390'),F('.69597400')
    assert ranges(u1,v0)[0][1] < F('.49')**2 < ranges(u0,v1)[0][0]
    # The root has u in (u0,u1) and -v in (v0,v1).
    # Bound (1+u/(-v))/(8*pi*mu*u*u) using independence of the intervals.
    lo = (1+u0/v1)/(8*pi1*mu1*u1**2)
    hi = (1+u1/v0)/(8*pi0*mu0*u0**2)
    assert F('.9371477') < lo < hi < F('.9371482')
    print('ratio enclosed by', float(lo), float(hi))


def area(vertices):
    return abs(sum(x*y1-x1*y for (x,y),(x1,y1) in
                   zip(vertices, vertices[1:]+vertices[:1])))/2


def regions():
    diamond = [(F(0),1),(F(1),0),(F(0),-1),(F(-1),0)]
    assert area(diamond) == 2
    for a,b in [(F(7,10),F(4,5)),(F(29,41),F(50,63)),(F(1),F(1))]:
        triangle = [(0,0),(1/a,-1/a),(1/a,1/b)]
        assert area(triangle)/area(diamond) == (1+a/b)/(4*a*a)
        for i in range(101):
            s = F(i,100)
            cut = [(x*s,y*s) for x,y in triangle]
            assert area(cut) == s*s*area(triangle)
        for i,j in product(range(-25,26), repeat=2):
            x,y = F(i,12),F(j,12)
            assert (x+y > 0 and a*x-b*y > 0 and a*x < 1) == (
                0 < x < 1/a and -x < y < a*x/b)


def discrete_profiles():
    # Replace the normal distribution by a symmetric grid. k = -v/(u-v).
    points = tuple(range(-4,5))
    n = len(points)
    u,v = F(3,2),-F(5,2)
    k = -v/(u-v)
    optimal = sum(t for t in points if t > u)
    reference_score = -sum(t for t in points if v < t < u)
    total = 0
    for colors in product('hgc',repeat=n):
        h = [x for x,c in zip(points,colors) if c == 'h']
        g = [x for x,c in zip(points,colors) if c == 'g']
        c = [x for x,c in zip(points,colors) if c == 'c']
        if len(g) < 4 or -sum(g) > reference_score or not c:
            continue
        y = sum(c)
        p = sum(max(t-x,0) for t in c for x in g+h)
        r = sum(max(t-x,0) for x in c for t in g+h)
        a = sum(max(u-x,0) for x in c) + sum(max(x-u,0) for x in g+h)
        z = sum(max(x-v,0) for x in h) + sum(max(v-x,0) for x in g+c)
        assert p-r == n*y
        assert a == optimal-y+u*(len(c)-3)
        assert z == optimal-y-sum(g)-reference_score-v*(len(h)-2)
        cap = k*a+(1-k)*z
        wv = sum(max(min(t,u)-v,0) for t in points)/n
        slack = min(1-wv/(-v),F(len(c),n),1-F(len(c),n)/k)
        assert 0 < slack <= 1
        assert r <= n*(1-slack)*cap <= n*(1-slack)*(optimal-y)
        total += 1
    assert total > 100
    print('finite profiles with positive slack', total)


if __name__ == "__main__":
    constants()
    regions()
    discrete_profiles()
