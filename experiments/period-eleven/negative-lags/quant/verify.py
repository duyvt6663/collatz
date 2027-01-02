"""Exact arithmetic for the negative-lag estimates and abstract control."""
from fractions import Fraction as Q
from math import isqrt
assert __debug__
for p in range(1,129):
    z=p
    for _ in range(1000):
        if z==1: break
        z=(3*z+1)//2 if z%2 else z//2
    assert z==1
assert Q(148,64) < Q(1323,1000)**3
assert (3*Q(1323,1000)+Q(1,128))/4 < 1
assert Q(131,100)**3 < Q(18,8)
assert Q(81,16)+Q(65,16*128)<4*Q(131,100)
q=Q(221,2500)
beta=1-1/(16*q)
K=512*(1-q)/(1-8*q)
assert Q(9,16)*(1-q)/(1-8*q)/beta < Q('2.445')**2
assert Q('2.445')**6 < 16*Q('1.576')**6

def cube_lower(t):
    a,b=0,3*10**9
    while b-a>1:
        m=(a+b)//2
        if t.denominator*m**3<=t.numerator*10**27:a=m
        else:b=m
    return Q(a,10**9)

for D,goal in [(1,'1.576'),(2,'1.698'),(3,'1.713'),(None,'1.722')]:
    old=lambda i: max(0,i-D+1) if D else 0
    def cost(y,i,cap=False):
        m=old(i)
        return y*y+2*y*(min(m,2) if cap else m)
    O=Q(4,3)*(4-D)+Q(4,9) if D else 0
    P=(Q(8,3) if D in (1,2) else Q(5,3)) if D else 0
    rows=0
    for a in range(1,4):
      for b in range(a,12):
        for c in range(b,32):
            s1=7+a*a+cost(b,1)+a*a
            s2=s1+18+cost(c,2)+cost(b,1,True)
            t=max(Q(a*a+1+(a>=2)),Q(s1,8),Q(s2,64))
            if (a,b,c)==(1,3,10):t=max(t,Q(148,64))
            if t>=16:continue
            C=s2+9+cost(c-a,2,True)-(sum((h+1)**2+min(2,h+1)**2 for h in range(3-D,3)) if D else 0)
            assert 4*C<=K*t
            r=cube_lower(t)
            X=Q(256,3)*Q(goal)*r*r-64*a-16*b-4*c
            Y=Q(15,16)*X-b-Q(c,4)
            assert X>0 and Y>0
            assert beta*((X+O)**2+q*(Y+P)**2)+C>K*t,(D,a,b,c,t)
            rows+=1
    print('D',D or '>=4','profiles',rows,'strict upper',goal)

x=Q(1311,1000)
D=6
def new(i):
    if i<0:return 0
    if i<3:return [1,3,9][i]
    if i>24:return 2**(i-24)*new(24)
    return isqrt(169*8**i//100)
def old(i):
    if i<0:return 0
    return i+1+(2**(i-4) if i>=5 else 0)
for f in (new,old):
    for i in range(30):assert f(i)>=2*f(i-1)-f(i-2)
M=sum(Q(3*new(i),4**(i+1)) for i in range(25))/x**2
assert M>Q('1.69')
def terms():
    for i in range(30):
        yield Q(2**i),old(i)**2
        yield x*2**i,new(i)**2+2*new(i)*old(i-D)
A=list(terms())
assert A==sorted(A)
s=0
for y,w in A:
    s+=w
    if y>=2**27:assert 27*s<=19*y**3
all_terms=[]
for d in range(50):
    all_terms.extend((y*Q(3,2)**d,w) for y,w in A if y*Q(3,2)**d<2**27)
assert Q(3,2)**50>=2**27
s=0
for y,w in sorted(all_terms):
    s+=w
    assert s<=y**3
print('control breakpoints',len(all_terms),'truncated mass',M,'>1.69')
