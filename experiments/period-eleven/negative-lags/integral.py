"""Certify the all-height square integral by an upper sum, using integers only."""
from math import isqrt
from fractions import Fraction as F
assert __debug__

# Keep the scale a on the grid k/R. Use upper bounds in units of 1/B.
R, B = 10000, 10**8
assert 12599**3 < 2*R**3 < 12600**3
assert 707107**2>10**12//2
assert F(104901,100000)**2 > F(109,100)+2*(F(7,100)**2 + F(7,400)**2)
# A reference p > 128 suffices for all thresholds below.
assert F(3,2)+F(1,2*128) < F(1505,1000)
assert F(9,4)+F(5,4*128)<F(226,100)
assert F(27,8)+F(19,8*128)<F(34,10)
assert 2+F(1,128)<F(201,100)
assert 4+F(2,128)<F(402,100)

def bound(k):
    # Outer cells may intersect the range only partially.
    num = (k+1)**3
    def term(i):
        lo = (2**i)*k
        used = 1 + (lo>=15050) + (lo>=22600) + (lo>=34000)
        used += 4*(lo>=20100) + 9*(lo>=40200)
        cap = 8**i*num//R**3 - used
        if i == 0 and k+1 <= 2*R:
            cap = min(cap, 1 if num < 4*R**3 else 2)
        assert cap>=0
        return isqrt(cap*B**2)+1
    # i >= 6, with (1/sqrt(2))^6 = 1/8.
    tail = (isqrt(num*B**2//R**3)+1)*10**6
    tail = tail//(8*(10**6-707107))+1
    rest = sum(term(i)//4**i+1 for i in range(1,6)) + tail
    upper = term(0) + (104901*rest)//100000 + 1
    # Sum of squares at this a, times da/a <= da*(3/4)^2
    #   * (upper/B)^2 / (a^5*(1+3/10*15/64+14/100/16+35/1000/64)^2).
    den = 16*k**5*B**2*13819**2
    return (9*R**4*upper**2*12800**2*10**12)//den+1

total = sum(bound(k) for k in range(12599,25200))
print("integral upper", F(total,10**12))
assert total < 1746*10**9
