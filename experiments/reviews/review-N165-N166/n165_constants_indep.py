# Independent check of the N165 constants, with Decimal at 50 digits and direct
# evaluation of the combinatorial quantities (not via the binomial-theorem bound).
from decimal import Decimal as mpf, getcontext
import decimal
getcontext().prec = 50
log = lambda x: mpf(x).ln()
exp = lambda x: mpf(x).exp()
import math
floor = lambda x: int(math.floor(x))
class _mp: e = mpf(1).exp()
mp = _mp
from math import comb, floor as ifloor
L2, L3 = log(2), log(3)
d = mpf('1.6178'); p = mpf('0.618'); q = L2/L3; al = L3/L2
gamma = d*L2 - L3
short_rate = L3 + log(p) + (d-1)*log(1-p)
H = lambda x: -x*log(x)-(1-x)*log(1-x)
print('gamma = d ln2 - ln3 =', gamma)
print('short-case rate  ln3+ln p+(d-1)ln(1-p) =', short_rate)
print('KL(0.63||1/2) = ln2 - H(0.63) =', L2 - H(mpf('0.63')))
print('ternary-tail rate ln3+ln .63+(alpha-1)ln .37 =', L3+log(mpf('0.63'))+(al-1)*log(mpf('0.37')), ' (alpha-1 =', al-1, ')')
print('final exponent 0.0227*0.979/ln3 =', mpf('0.0227')*mpf('0.979')/L3, '; 3^k/Y exponent at k=0.979 log3 Y: 0.021')
# direct: 3^-k binom(floor(dk),k) <= C exp(-0.0228k)?  report sup of 3^-k binom * exp(0.0228k)
worst = max((mpf(comb(ifloor(1.6178*k), k)) / mpf(3)**k * exp(mpf('0.0228')*k), k) for k in range(1, 3001))
print('max_k<=3000 of 3^-k binom(floor(dk),k) e^{0.0228k} =', worst[0], 'at k', worst[1])
# exact fair-bit tail  Pr(Bin(k,1/2) >= q(k-1))  vs e^{-0.034k}
def tail(k):
    a0 = int(floor(q*(k-1)))
    while a0*L3 < (k-1)*L2: a0 += 1
    return mpf(sum(comb(k, a) for a in range(a0, k+1))) / mpf(2)**k
worst = max((tail(k)*exp(mpf('0.034')*k), k) for k in range(1, 3001, 7))
print('max_k of Pr(P_k>=1/2) e^{0.034k} =', worst[0], 'at k', worst[1])
# ternary tail sum_{a>=k} binom(floor(alpha a), a) 3^-a  vs e^{-0.054k}
terms = [mpf(comb(int(floor(al*a)), a)) / mpf(3)**a for a in range(1, 4001)]
worst = max((sum(terms[k-1:]) * exp(mpf('0.054')*k), k) for k in range(1, 3001, 50))
print('max_k of sum_{a>=k} binom(floor(alpha a),a)3^-a e^{0.054k} =', worst[0], 'at k', worst[1])
# long case arithmetic: (3/2)^k - 1 <= Y/2^k when 3^k <= Y, and Z>2Y iff k > ln4/gamma
print('k needed for Z=(Y/2)e^{gamma k} > 2Y:', L2*2/gamma)
print('k e^{-(gamma-0.0227)k} sup =', 1/((gamma-mpf('0.0227'))*mp.e))
