"""Integer and rational bounds for the ten-window exclusion."""
from fractions import Fraction as F

lo,hi = F(158496,100000), F(158497,100000)
assert 2**158496 < 3**100000 < 2**158497
f = 11*hi-14
delta = 14-4*f
G = sum((4*lo/5)**s for s in range(10))
Q = sum(hi**s for s in range(10))
assert (delta*G-5)/Q > F(26,1000)
assert 9+10*lo-f-5*delta > 20
assert 5*delta*G-1 > 0
assert (4*lo/5)>1 and 10*lo>14
print("bounds",float((delta*G-5)/Q),float(9+10*lo-f-5*delta))
k=2200
assert 20+F(26,1000)*k>77
for _ in range(10):
    print(k)
    k=4*k//5
