"""Rational certificate for four rank counts; no external dependencies."""
from fractions import Fraction as Q

assert __debug__
q = Q(221, 2500)
assert Q(1, 16) < q < Q(1, 8)
beta = 1 - 1/(16*q)
B = Q(101,100)*8**4*(1-q)/(1-8*q)
delta = [0,1,2,2]
fit = [[1,2,7,20,195],[1,2,6,18,171],[1,2,5,16,150],[1,2,4,14,131]]
R = []
for s, row in zip(delta, fit):
    weights = [q**max(0,s+i-4) for i in range(4)] + [beta*q**s]
    R.append([a*t for a,t in zip(weights,row)])
loss = B + sum(x*y for rr,row in zip(R,fit) for x,y in zip(rr,row))
for d in (3,2,1):
    a,b,c,e,y = R[d]
    assert min(b,c,e,y) >= 0
    if a < 0:
        assert d in (1,2)
        loss -= 2*a*(1 if d==1 else 3)
        a = Q(0)
    additions = [a-c,b-e,c-y,e-y/4,15*y/16]
    R[d-1]=[x+v for x,v in zip(R[d-1],additions)]
a,b,c,e,y=R[0]
assert y>0
assert 16*y-c>2*(4*y-e)>0
target=Q(2259,1000)
min_tail = target*256*4/3-256*Q(9,4)
gap = 2*(a+2*b+7*c+20*e+y*min_tail)-loss
assert 18 < gap < 19
assert Q(4,3)+Q(1,1024)>Q(1334,1000)
assert target-Q(1334,1000) == Q(37,40)
print("gap lower", gap, "late weight <", Q(37,40), "generator weight <", Q(111,160))
