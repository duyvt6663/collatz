"""Exponent bookkeeping of N246 sections 2-4, exact decimals, plus the size of x at which
each 'for large x' inequality starts to bite (constants as written; implicit >> constants ignored)."""
from decimal import Decimal as D, getcontext
import math
getcontext().prec = 30
e_trips, e_seg = D('0.3199'), D('0.34')
n_exp = e_seg - e_trips                      # trip length exponent
assert n_exp == D('0.0201')
after_na = e_trips - n_exp; assert after_na == D('0.2998')
B = D('0.0025'); after_batch = after_na - B; assert after_batch == D('0.2973')
dur = e_seg - after_batch; assert dur == D('0.0427')
after_lb = after_batch - dur; assert after_lb == D('0.2546')
gap_corr = D('0.04') + dur; assert gap_corr == D('0.0827')   # L l /(3x) <= x^{1.04} x^{0.0427} / x
bins = 2*(n_exp + D('0.03')) + gap_corr + D('0.03'); assert bins == D('0.2129')
left = after_lb - bins; assert left == D('0.0417') and left > D('0.04')
g = D('0.04') * D(math.log2(1.5)); print('0.04*log2(3/2) =', g, '-> fit error exponent', D('-0.03') + g)
assert D('-0.03') + g < D('-0.0066')
print('all exponent identities hold')
# where the stated bounds become meaningful (constants as printed)
print('B/800 > 1/2 needs x^0.0025 > 400: log10 x > %.1f' % (400*math.log10(400)))
print('(3/2) x^-0.0066 < 1/2 needs log10 x > %.1f' % (math.log10(3)/0.0066))
print('6(2B/100+2)+1 = 0.12B+13 < B/2 needs B > %.1f -> log10 x > %.0f' % (13/0.38, math.log10(13/0.38)/0.0025))
print('2^l > L with l >= B/2-2 and L <= x^1.04: needs x^0.0025/2-2 > 1.04 log2 x: log10 x > ~%d' %
      next(k for k in range(1, 5000) if 10**(0.0025*k)/2-2 > 1.04*k*math.log2(10)))
