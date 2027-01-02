"""Exact checks for the six-step rank transfer, with two inverse ranks."""
from fractions import Fraction as Q
from math import isqrt
assert __debug__
q=Q(221,2500)
beta=1-1/(16*q)
K=512*(1-q)/(1-8*q)
assert Q(9,16)*(1-q)/(1-8*q)/beta < Q('2.445')**2
assert Q('2.445')**6 <16*Q('1.577')**6
def cube_lower(t):
    a,b=0,3*10**9
    while b-a>1:
        m=(a+b)//2
        if t.denominator*m**3<=t.numerator*10**27:a=m
        else:b=m
    return Q(a,10**9)
for limit,g in [(4,'1.577'),(0,'1.687')]:
    rows=0
    for a in range(1,4):
      for b in range(a,12):
        for c in range(b,32):
            s1=7+2*a*a+b*b
            s2=s1+18+c*c+b*b
            t=max(Q(limit),Q(a*a+1+(a>=2)),Q(s1,8),Q(s2,64))
            if not limit and (a,b,c) in [(1,3,9),(1,3,10)]:t=max(t,Q(5,2))
            if t>=16:continue
            C=s2+9+(c-a)**2+2*(a*a+(a+b)**2+q*(b+c)**2)
            assert 4*C<=K*t
            r=cube_lower(t)
            X=Q(256,3)*Q(g)*r*r-64*a-16*b-4*c
            Y=Q(15,16)*X-b-Q(c,4)
            assert X>0 and Y>0
            assert beta*(X**2+q*Y**2+q*q*Q(50,16)*X*X)+C>K*t,(a,b,c,t)
            rows+=1
    print('lower',limit,'profiles',rows,'strict upper',g)
# Negative starts through k=-2 excluded, old descendants fit, rank separation.
assert Q(5,2)<Q(1358,1000)**3
assert Q(27,32)*Q(1358,1000)<Q(5,4)
assert Q(243,256)*(1+Q(1,3*128))**6<1
assert Q(149,64)<Q(1326,1000)**3
assert (3*Q(1326,1000)+Q(1,128))/4 <1
assert Q(81,16)*(1+Q(1,128))<8*Q(131,100)/2
assert Q(9,4)>Q(131,100)**3
assert Q(1582,1000)**2>Q(5,2)
assert (1-1/Q('3.42'))**2>Q(1,2)
for a in range(3):
    residues=[(a+i)%3 for i in range(3)]
    partners=[(2*a+1+i)%3 for i in range(3)]
    lags=[i+1 for i,z in enumerate(sum(([v,w] for v,w in zip(residues,partners)),[])) if z==1]
    assert lags==[[2,3],[1,4],[5,6]][a]
    pair=[2,3] if a==0 else [1,4] if a==1 else [0,5]
    for n in range(7):
        assert sum(max(0,n+1-i) for i in pair)<=n+1+max(0,n-4)
loss=(0,5,13,28)
def check(d):
    L=(Q(3,2)**(3*d-3)/8**6)
    R=(Q(3,2)**(3*d)/8**5)
    a=Q(isqrt((L*10**18).__floor__())+1,10**9)
    b=Q(isqrt((R*10**18).__floor__())+1,10**9)
    z=(a+b)*64*Q(1582,1000)*Q(342,100)
    print('row',d,'increment below',loss[d]-loss[d-1])
    assert z<loss[d]-loss[d-1]
for d in range(1,4):check(d)
for c in [9,10]:
    for e in range(c,36):
        t=max(Q(9,4) if c==9 else Q(149,64),min(Q(19,8),Q(2*(10+c*c)+20+e*e+57+34,512)))
        t=max(t,Q(2*(10+c*c)+20+e*e+30+34,512))
        if t>=Q(5,2):continue
        C=2*(10+c*c+e*e)+2*(10+c*c)+55+34+2*(c+3)**2+2*q*((e+c)**2+e*e)
        assert 4*C<=8*K*t
        r=cube_lower(t)
        X=Q(1024,3)*Q('1.687')*r*r-256-192-16*c-4*e
        assert X>loss[-1]
        gap=beta*q*q*Q(50,16)*X**2+beta*sum(q**shift*(X-l)**2 for shift,l in zip([0,1,2,2],loss))+C-8*K*t
        if e>=28:print('front',c,e,'t >=',t,'gap >',int(gap))
        assert gap>0
