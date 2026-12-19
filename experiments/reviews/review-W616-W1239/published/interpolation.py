"""Exact interpolation and arithmetic checks for the 47/16 transfer at width 20.
No Fourier computation. Uses raw moments from prepending a decision bit."""
from fractions import Fraction as F
from math import comb, factorial
M=20
N,Q,S,A,U,V=1<<M,8192,1<<42,1<<30,1<<46,10**6<<34
def atan(z,count):
    return sum(F((-1)**i,(2*i+1)*z**(2*i+1)) for i in range(count))
lo=16*atan(5,22)-4*atan(239,21)
hi=16*atan(5,21)-4*atan(239,22)
assert 6908435304714 < S*lo/2 < S*hi/2 < 6908435304716
assert hi<2*F(8,5)
# Trigonometric polynomial truncation. Two signed shifts cost <2.6
# units before division, so each update adds <3 units.
e=total=0
for j in range(2,23,2):
    e=3+e*F(64,25*j*(j-1))
    total+=e
assert total<60 and S*F(8,5)**24/factorial(24)<1
assert 2*(60+1+2)**2<100**2
# The product of the two approximate roots has error <203/S.
assert 200+F(10000,S)+2<203
assert 203+F(203*6000,S)+2+2<300
assert 300*M<65536
# Raw sums grouped by count. F maps to 2F or 2F+3^j.
mom=[[1,0,0,0,0]]
for m in range(M):
    nxt=[[0]*5 for _ in range(m+2)]
    for j,row in enumerate(mom):
        for k in range(5):
            nxt[j][k]+=row[k]<<k
            nxt[j+1][k]+=sum(comb(k,t)*(row[t]<<t)*3**(j*(k-t)) for t in range(k+1))
    mom=nxt

def upper_47(x):
    a,b=0,1
    while b**47<x:
        b*=2
    while b-a>1:
        c=(a+b)//2
        if c**47<x:
            a=c
        else:
            b=c
    return b
err=0
for j,row in enumerate(mom):
    h,f=row[:2]
    assert h==comb(M,j)
    def centered(k):
        return sum(comb(k,t)*row[t]*h**t*(-f)**(k-t) for t in range(k+1))
    s2,s4=centered(2),centered(4)
    assert min(s2,s4)>=0
    # The common denominator power is 2*15 + 4*16 = 94 = 2*47.
    z=upper_47(s2**15*(N*s4)**16)
    err+=F(63**j*37**(M-j)*z,100**M*(h*N)**2)
err*=hi**2/(2*Q**2)
assert err<F('.00173')
print('endpoint interpolation upper',float(err),'margin',float(F('.00173')-err))
# Integer ranges. Upper magnitude allowance includes the sqrt proposal
# and 65536 error units, ceiled on a coarser grid.
assert 4*3**M*Q<2**63 and 3**M*N<2**63
assert (1<<43)*(N*Q)<2**127
assert 100*2*S<2**63 and 8*S*S<2**127
assert V%A==U%A==0
assert (M+1)*(S+2*65536+255)*10**6//256 < 2**63
assert (M+1)*F(300*M+2+65536+255,S)<F(1,1000)
ymax=(V+V//1000+V//A-1)//(V//A)
assert ymax*A<2**63 and ymax*ymax*(U//A)<2**127
assert N*2*U*(V+V//1000)<2**127
print('positive aggregate bound bits',(N*2*U*(V+V//1000)).bit_length())
