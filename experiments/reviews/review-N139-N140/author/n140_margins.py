from fractions import Fraction as F
def log(x):
    z=(x-1)/(x+1)
    assert abs(z)<=F(1,2)
    return 2*sum((z**i)/i for i in range(1,161,2))
# Every log argument below is rational. The tail is < 1e-45.
a,b=log(F(2)),log(F(3))
p=2-b/a
r=1-p
t=F(93,100)
G=p*log(sum(t**j for j in range(4)) / 2)+p*a-r*log(t)
# enclose p and r by nearby rationals before taking logs
assert F(415037,10**6)<p<F(415038,10**6)
H=-p*log(F(415037,10**6))-r*log(F(584962,10**6))
assert a/b*(b/F(16,10)-H)>F(501,100000)
assert a/b*(b/F(17,10)-G)>F(455,10000)
assert (b/F(17,10)-G)/r>F(1234,10000)
assert b/G>F(19139,10000)
print(float(G),float(H),float(a/b*(b/F(16,10)-H)),float(b/G))
