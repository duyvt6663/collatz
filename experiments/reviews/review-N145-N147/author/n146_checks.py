from fractions import Fraction as F
def log(x):
    k=0
    while x<F(1,2):
        x*=2
        k-=1
    z=(x-1)/(x+1)
    assert abs(z)<=F(1,2) and k>=-20
    return 2*sum(z**j/j for j in range(1,161,2)) + (k*L if k else 0)
L=log(F(2))
G=log(F(3))
# Outward bounds for q and p.
q=F(630929753,10**9)
p=F(415037499,10**9)
e=F(1,10**9)
assert q+e/100<L/G<q+e-e/100
assert p+e/100<2-G/L<p+e-e/100
for P,n in [(10600,84470),(11000,61900),(12000,36470),(12664,26170),
            (13000,21980),(14000,12200),(15000,5290),(16000,581),
            (16100,246),(16180,18),(16188,0)]:
    d=F(n,10**6)/q
    x=min(F(1,2),p+e+2*d)
    if p+2*F(n,10**6)/(q+e)>F(1,2):
        x=p+2*F(n,10**6)/(q+e)
    H=-x*log(x)-(1-x)*log(1-x)
    J=(1+d)*log(1+d)-(d*log(d) if d else 0)
    assert (q+e)*(H+J)+F(1,10**8)<L*10000/P
    assert 2*log((1-p-e-2*d)/(p+e+2*d))+log(1+d)-(log(d) if d else -1)>F(1,100)
    print(P,n)
