from fractions import Fraction as F

def log_bounds(x):
    t=F(x-1,x+1)
    lo=sum(2*t**i/i for i in range(1,100,2))
    return lo,lo+2*t**101/(101*(1-t*t))

B=2075<<60
P,Q=114208327604,72057431991
R,S=103768467013,65470613321
theta=F(5488,10000)
L,l=log_bounds(2)
M,m=log_bounds(3)
assert P*S-Q*R==1
assert R*l-S*M<0<P*L-Q*m
assert P+R==217976794617
z=P*L-Q*m
slack=3*B*z-theta*Q
assert slack>220
assert 3*B*L/Q>220
print("normalized ceiling",float(3*B*z/Q))
print("excess after tail",float(slack-220))
print("excess for a strictly larger ratio",float(3*B*L/Q-220))
print("sufficient verification level for this average",int((theta*Q+220)/(3*(1<<60)*z))+1)
