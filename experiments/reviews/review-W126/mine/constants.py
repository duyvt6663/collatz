# W126 constants and where the asymptotic statements start to bite.
from math import log, log2, sqrt, exp, ceil, floor, comb, pi
q = log(2)/log(3); r = 1-q
hnat = -q*log(q) - r*log(r); beta = hnat/log(2)
print("q=%.6f beta=%.6f 2q-1=%.5f" % (q, beta, 2*q-1))
# 1. leading constant 15*30000*5*ln2
print("1. 450000*5*ln2 = %.1f  (< 2,000,000)" % (450000*5*log(2)))
# 2. N156 drift bound with M=2000R: exponent per R
print("2. Hoeffding exponent per R: 2000*(2q-1-9/2000)^2/2 = %.2f  (>= 60)" % (2000*(2*q-1-9/2000)**2/2))
# 3. test bound exp(M - K h/10) with K = ceil(30000R/h): exponent per R <= 2000 - 3000 = -1000 (+1)
print("3. M - Kh/10 <= 2000R+1 - 3000R = -1000R+1  (< -60R)")
# 4. D/lnN at the upper end R = sqrt(lnN lnlnN)/5000 ; k ~ lnN/h_nat
for LN in (1e20, 1e40, 1e80, 1e200):
    R = sqrt(LN*log(LN))/5000
    Dv = 2e6*R*R/log(R); k = (LN/beta + 3*R)/log(2)
    print("4. lnN=%.0e  R=%.3e  D/lnN=%.4f  k/lnN=%.4f  D<k: %s" % (LN, R, Dv/LN, k/LN, Dv < k))
# limiting D/lnN = 2e6/(2.5e7 * 1/2) = 0.16
print("   limit D/lnN -> 2e6/(25e6*0.5) = %.2f ; 1/(beta ln2) = %.4f" % (2e6/(25e6*0.5), 1/(beta*log(2))))
# 5. h = floor(log2 R / 5) >= 3 needs R >= 2^15; mask-class constant C = 4 + 2*maxatom*2^h with n >= sqrt R - h
def C_of(R):
    h = floor(log2(R)/5); n = sqrt(R) - h
    maxatom = 1/sqrt(2*pi*n*q*r)      # Stirling scale of the largest binomial atom
    return h, 2**(2) + 2*maxatom*2**h
for e in (15, 20, 25, 30, 40, 60, 100):
    R = 2.0**e; h, C = C_of(R)
    lhs = C*((1+exp(-1))/2)**h
    print("5. R=2^%d h=%d C=%.3f  C((1+1/e)/2)^h=%.4f  e^-h/10=%.4f  ok=%s" % (e, h, C, lhs, exp(-h/10), lhs <= exp(-h/10)))
# 6. explicit D inequality 15R(K+1)+(M+1)sqrtR + nonzero-d positions <= D, nonzero-d part per N156:
#    10M excess + (M+1)(2+log2(8R+M)) + M disagreements
def total(R):
    h = floor(log2(R)/5); K = ceil(30000*R/h); M = ceil(2000*R)
    nz = 10*M + (M+1)*(2+log2(8*R+M)) + M
    return 15*R*(K+1) + (M+1)*sqrt(R) + nz, ceil(2e6*R*R/log(R))
for e in (25, 30, 40, 60, 80, 100):
    R = 2.0**e; t, Dv = total(R)
    print("6. R=2^%d  total=%.3e  D=%.3e  total<=D: %s  D<40000R^2 (beats N156): %s" % (e, t, Dv, t <= Dv, Dv < 40000*R*R))
# 7. when does W126 improve on N156: 2e6/lnR < 40000 <=> lnR > 50
print("7. D < 40000 R^2  <=>  ln R > 50  <=>  R > %.3e" % exp(50))
# 8. when is W126's upper end above N156's sqrt(lnN)/1000: sqrt(lnlnN) > 5 <=> lnN > e^25
print("8. W126 upper end > N156 upper end  <=>  ln ln N > 25  <=>  ln N > %.3e" % exp(25))
# 9. with the explicit constant of item 5 the bound E e^{-J} <= e^{-h/10} needs h >= 6, i.e. R >= 2^30
print("9. lower end (lnN)^(1/3) >= 2^30 (h>=6)  <=>  lnN >= %.3e" % 2.0**90)
# 10. smallest lnN with lower end <= upper end
lo, hi = 10.0, 1e40
for _ in range(200):
    mid = sqrt(lo*hi)
    if mid**(1/3) <= sqrt(mid*log(mid))/5000: hi = mid
    else: lo = mid
print("10. range (lnN)^(1/3) <= sqrt(lnN lnlnN)/5000 is nonempty from lnN ~ %.3e" % hi)
# 11. pairs count exp(15R): (9R+1)*2*e^{10R}*3^{R+1}  ->  exponent 10 + ln3 = %.3f per R
print("11. initial pairs: exponent per R = 10 + ln 3 = %.3f (< 15)" % (10 + log(3)))
# 12. word weight: -hk + S ln(q/r)/ln3, S >= -7R
# 13. N156's own argument only needs 40000R^2 < k ~ lnN/(beta ln2): R < sqrt(lnN/(40000 beta ln2)) = sqrt(lnN)/c
c = sqrt(40000*beta*log(2))
print("13. N156 argument natural upper end: sqrt(lnN)/%.1f ; W126's sqrt(lnN lnlnN)/5000 exceeds it iff lnlnN > %.0f" % (c, (5000/c)**2))
print("12. ln(q/r)/ln3 = %.4f ; 7R*that = %.3fR ; plus 3*beta R = %.3fR -> total %.3fR (< 8R)" % (log(q/r)/log(3), 7*log(q/r)/log(3), 3*beta, 7*log(q/r)/log(3)+3*beta))
