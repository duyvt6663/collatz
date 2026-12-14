"""Referee check of the W19 inequality chain with 120-digit Decimal logs (independent of the
author's artanh series).  Deficits are the ones produced by count.c (identical to the author's).
"""
from decimal import Decimal as Dd, getcontext
from fractions import Fraction as Fr
getcontext().prec = 130
EPS = Dd(10) ** -115
LN2, LN3 = Dd(2).ln(), Dd(3).ln()
V = Dd(2) ** 60
rows = {
  'A': dict(a=103768467013, b=65470613321, p=114208327604, q=72057431991, n=41, T=595, C=2331,
            passes=[(3781, 4370290748713), (2343, 3166001837835)], ind=(3781, 59932960598)),
  'B': dict(a=1193652440098, b=753110839881, p=217976794617, q=137528045312, n=44, T=609, C=27470,
            passes=[(44247, 6895383550123), (27527, 5892994361352)], ind=(44247, 59332961198)),
}
for name, r in rows.items():
    a, b, p, q, n, T, C = (r[k] for k in 'a b p q n T C'.split())
    print(f'--- row {name}: a/b={a}/{b} p/q={p}/{q}')
    assert p * b - a * q == 1
    l23 = LN3 / LN2
    print(' a/b < log2 3 < p/q:', Dd(a) / b < l23 < Dd(p) / q)
    print(' (a+p-1)ln2 < (b+q)ln3:', (a + p - 1) * LN2 < (b + q) * LN3,
          ' slack in units of ln2:', float(((b + q) * LN3 - (a + p - 1) * LN2) / LN2))
    gap = (Dd(p) / q + Dd(1) / (q * (b + q))) * LN2 - LN3
    for c in (C, 2075, 2048):
        print(f'  upper-side exclusion ratio at C={c}:', float(gap * 3 * c * V))
    delta = p * LN2 - q * LN3
    R = q / (3 * delta * V)
    eta = delta + Dd(q) / (3 * 2075 * V - 1)
    print(' delta=%.6e  R=%.6f  eta=%.6e  4q*eta=%.4f  2qE=%.4f' % (delta, R, eta, 4 * q * eta, 2 * q * eta / LN2))
    base = 1 / (2 * LN2) + Dd(1) / q
    print(' grid-only bound (U=0): M/V < %.4f' % (R * base / (1 - 2 * eta)))
    Umax = Dd((q - 2 * n) * T) / (128 * n * q)
    print(' F=0 ceiling: mean >= %.6f, M/V < %.4f' % ((base - Umax) / (1 - 2 * eta), R * (base - Umax) / (1 - 2 * eta)))
    cap = None
    for capin, F in r['passes']:
        U = Dd((q - 2 * n) * T - F) / (128 * n * q)
        mean = (base - U) / (1 - 2 * eta)
        lim = R * mean
        # largest deficit for which this pass still yields limit < floor(limit)+1 target
        target = Dd(int(lim) + 1)
        print(' pass cap=%d F=%d U=%.7f mean=%.7f M/V<%.6f -> new cap %d' % (capin, F, U, mean, lim, int(lim) + 1))
        cap = int(lim) + 1
    # margin of the final pass against C
    capin, F = r['passes'][-1]
    # need R*(base-U)/(1-2eta) < C  <=>  U > base - C(1-2eta)/R
    Uneed = base - C * (1 - 2 * eta) / R
    Fmax = (q - 2 * n) * T - Uneed * 128 * n * q
    print(' final: need U > %.7f; deficit may grow to %.6e (have %d, factor %.5f)' % (Uneed, Fmax, F, Fmax / F))
    # first-pass sensitivity: if the final pass used cap=C directly would it still close?  (not needed)
    capi, Fi = r['ind']
    frac_pos = Dd((q - 2 * n) * 11 - Fi) / (n * q)
    below = 1 - frac_pos + Dd(10) / q
    print(' section 6: positive-height fraction >= %.6f, fraction below 2B < %.6f' % (frac_pos, below))
    print(' needed mean at C=2075 for this row: %.6f' % (2075 / R))
