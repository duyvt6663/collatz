from fractions import Fraction as F
def ln(x):
    a=(x-1)/(x+1)
    assert abs(a)<F(51,100)
    return 2*sum(a**j/j for j in range(1,151,2))
lg=ln(F(3))
b=ln(F(2))
t,z=F(331,1000),F(800534,10**6)
assert lg>F(109861,100000)
p=2-lg/b
a=(-p*ln(t)-(1-p)*ln(z))/lg
c=b/(ln(z)-ln(t))
assert a<F(536151,10**6) and c>F(78484,10**5)
u=F(1701,1000)
span=F(0)
rare=F(998,1000)
for j in range(17):
    span+=u/F(109861,100000)
    drop=rare-F(17,200)-F(536151,10**6)*u
    assert drop>0
    u-=F(78484,100000)*drop

assert span<25 and u<rare
delta=F(3,10000)
assert 25*delta*(1-ln(delta*4096)+12*b)<F(69,1000)
v=t/(1-t)
f=v*(z+z*z+z**3)
B=[v]
for i in range(1,401):
    B.append(v*sum(B[i-j]*z**j for j in range(1,min(3,i)+1)))
A=sum(x*x for x in B)+3*max(B[-3:])**2*f**2/(1-f**2)
assert f<1 and A*z**8/(1-z*z)<1
print(float(u),float(span),float(A*z**8/(1-z*z)))
