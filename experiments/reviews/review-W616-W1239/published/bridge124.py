"""Check constants, discrete selection, exact gap phases and a finite Fourier identity."""
from fractions import Fraction as F
from itertools import product
from cmath import exp
from math import pi

def ln_bounds(x):
    if x<1:
        a,b=ln_bounds(1/x)
        return -b,-a
    t=(x-1)/(x+1)
    assert 0<=t<=F(3,5)
    a=sum(2*t**i/i for i in range(1,100,2))
    return a,a+2*t**101/(101*(1-t*t))

l,L=ln_bounds(F(2))
d,D=ln_bounds(F(3))
gamma=ln_bounds(F(63,37))[0]/D
assert F(16,47)<gamma and ln_bounds(F(63,37))[1]/d<1
for R,theta in [('1.022002','.92651036'),('1.00990165','.92520776')]:
    g=1+ln_bounds(F(37,100))[0]/l+gamma-ln_bounds(F(R))[1]/(20*l)
    assert g*47/31>1-F(theta)
    print('factor, lower saving and inversion exponent',R,float(g*47/31),2-F('2.10')*(1-F(theta)))
assert 2-F('2.10')*(1-F('.92651036'))<F('1.85')
assert 3**200<2**317

def trail(seed,n):
    x=[seed]
    p=[F(1)]
    for i in range(n):
        y=x[-1]
        p.append(p[-1]*F(3 if y%2 else 1,2))
        x.append((3*y+1)//2 if y%2 else y//2)
    return x,p
# Toy windows: using the exact no-drop predicate is stronger than allowing epsilon.
tried=gaps=0
for seed in range(1,1<<15,2):
    x,p=trail(seed,15)
    if min(p)<1:
        continue
    tried+=1
    e=0
    while e+2<=15:
        j=e
        while j+2<=15 and min(p[j:j+3])<p[j]:
            j=min(range(j,j+3),key=lambda k:p[k])
        assert p[j]==min(p[e:j+1])
        assert 0<=x[j]-p[j]/p[e]*x[e]<=F(j-e,3)
        gaps+=j>e
        if j+2>15:
            break
        assert p[j]==min(p[j:j+3])
        e=j+2
assert tried and gaps
print('tested prefixes, nonempty gaps',tried,gaps)
# At two length-3 windows with k=2, insert a length-2 gap with one odd step.
# Compare a direct transfer of a low Fourier mode with the inserted zero label.
def center(x):
    return (x+F(1,2))%1-F(1,2)
def unit(x):
    return exp(2j*pi*float(x%1))
def count3(x):
    y,p=trail(x,3)
    return y[-1],p[-1]==F(9,8)
G=F(3,4)
for eta in [F(1,8),F(-1,8),F(0)]:
    t=G*eta
    coeff=[sum(unit(t*(count3(u)[0]-F(9,8)*u)-F(m*u,8))
               for u in range(8) if count3(u)[1])/8 for m in range(8)]
    for x in range(-5,40):
        y,good=count3(x)
        got=sum(coeff[m]*unit(center(F(m,8)+F(9,8)*t)*x) for m in range(8))
        assert abs(got-good*unit(eta*G*y))<1e-11
phases=set()
for i,j in product(range(8),repeat=2):
    eta=center(F(j,8))
    xi=center(F(i,8)+F(9,8)*center(G*eta))
    phases.add(xi)
assert len(phases)==64
print('Fourier recursion with a fixed gap label checked')
