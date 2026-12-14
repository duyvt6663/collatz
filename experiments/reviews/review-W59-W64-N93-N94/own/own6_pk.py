# Exact run frequencies p_k of W62/W63 from the per-T sum, compared with the closed form.
from fractions import Fraction as F
import math
rho = math.log(8) / math.log(9 / 8)
lam = F(9, 8)
def per_T(k, T):
    lo = F(1, 8**T) / lam**T
    hi = F(1, 8**T) * min(F(1, 8**(k - 1)), 1 / lam**(T - 1))
    return max(F(0), hi - lo)
def closed(k):
    s = max(1, math.ceil((k - 1) * rho))
    return F(1, 8**(s + k - 1)) - F(63, 64 * 9**s), s
for k in (1, 2, 3, 4):
    tot = sum(per_T(k, T) for T in range(1, 400))
    c, s = closed(k)
    tail = F(1, 8**399)
    print('k=%d s=%d p_k=%.6e  per-T sum (T<400) matches closed form within 8^-399: %s' % (k, s, float(c), abs(tot - c) <= tail))
print('rho = log_{9/8} 8 = %.6f, share of 18-step gaps -> %.5f' % (rho, rho - 17))
print('T=1 frequency 1/72 =', per_T(1, 1) == F(1, 72))
