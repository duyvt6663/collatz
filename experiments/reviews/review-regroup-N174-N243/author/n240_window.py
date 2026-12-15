from fractions import Fraction as F
from math import gcd

def log_bounds(n):
    z = F(n-1,n+1)
    low = 2*sum(z**(2*k+1)/(2*k+1) for k in range(60))
    return low, low+2*z**121/(121*(1-z*z))

L2,H2 = log_bounds(2)
L3,H3 = log_bounds(3)

p,q,r,s=79335,125743,111202,176251
assert q*r-p*s==1 and q+s==301994
assert p*H3<q*L2 and s*H2<r*L3
assert p//(3*(q*L2-p*H3))==7216102492
print('Farey check passed')
r = M = 0
for j in range(1,481):
    if 3**(r+1)<2**j:
        r += 1
    assert 3**r < 2**j < 3**(r+1)
    M = max(M,r*2**j//(3*(2**j-3**r)))
assert M==27155
print(M)
for x in range(2,M+1):
    y,ones = x,0
    for j in range(1,481):
        ones += y%2
        y = (3*y+1)//2 if y%2 else y//2
        if y<x:
            break
        assert 3**ones>2**j
