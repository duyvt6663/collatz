from fractions import Fraction as F
def log(x):
    z=(x-1)/(x+1)
    assert abs(z)<=F(1,2)
    return 2*sum(z**j/j for j in range(1,161,2))
def atan(x):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(50))
eps=F(1,10**40)
pi=16*atan(F(1,5))-4*atan(F(1,239))
a,b=log(F(2)),log(F(3))
lo,hi=F(63092975357,10**11),F(63092975358,10**11)
assert lo+eps<a/b<hi-eps
def H(x):
    return -x*log(x)-(1-x)*log(1-x)
def bound(qv,qh,d):
    return 27*(pi+d)**2*qv*(1-qv)*(b+d)**2*(a+d)/(8*(H(qh)-d)**2)
assert F(2464375,10**6)**3 < bound(hi,lo,-eps)
assert bound(lo,hi,eps) < F(2464376,10**6)**3
print(float(bound(hi,lo,-eps))**(1/3),float(bound(lo,hi,eps))**(1/3))
