# Constants used by N167 (2 implies 4) and N168: shell bound, tail sum, and the 4-implies-2 margin.
from fractions import Fraction as F
import math
b1 = 3**0.6/2; b2 = 0.75; b3 = 3/2**1.6
print('bases', round(b1,6), b2, round(b3,6), 'all < 0.99:', max(b1,b2,b3) < 0.99)
# 2[(b1)^k+(b2)^k+(b3)^k] <= 6 (0.99)^k for every k >= 1 (each term <= 0.99^k)
print('shell bound <= 6*0.99^k for k=1..5000:', all(2*(b1**k+b2**k+b3**k) <= 6*0.99**k for k in range(1,5001)))
# tail over shells k >= K+1: sum 6*0.99^k = 600*0.99^(K+1); one third = 200*0.99^(K+1)
for K in (0, 10, 100):
    s = sum(F(6)*F(99,100)**k for k in range(K+1, K+4001))
    closed = 600*F(99,100)**(K+1)
    print('K', K, 'partial sum/closed form', float(s/closed), ' <=1:', s <= closed)
# log(1+t) <= t and 1 - exp(-r) <= r
from decimal import Decimal as Dd, getcontext
getcontext().prec = 80
grid = [Dd(10)**-k for k in range(0, 30)]
print('ln(1+t)<=t and 1-exp(-r)<=r on grid (80-digit decimals):', all((1+t).ln() <= t for t in grid) and all(1-(-r).exp() <= r for r in grid))
# choice of K in 2 => 4: C w 200 (0.99)^(K+1) < 2^-m with C = 2^512
def K_for(w, m):
    lhs = 512*math.log(2) + math.log(w) + math.log(200) + m*math.log(2)
    return math.ceil(lhs / -math.log(0.99))
for w, m in ((7, 10), (10**6, 50), (2**100, 200)):
    K = K_for(w, m)
    ok = F(2)**512 * w * 200 * F(99,100)**(K+1) < F(1, 2**m)
    print('w', w, 'm', m, 'K', K, 'condition holds:', ok)
# 4 => 2 margin: limit of H_n (1+1/(3Y)) is H + H/(3Y) >= H + w/(3Y) > U when U - H < w/(6Y)
print('margin: w/(3Y) - w/(6Y) = w/(6Y) > 0, so the search for n terminates')
# C = 2^512 sufficiency from W127 (re-derived in review-W127-N162): ln C <= 594/3 = 198 < 512 ln 2
print('594/3 =', 594/3, '< 512 ln2 =', 512*math.log(2))
