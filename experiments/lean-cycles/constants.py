"""Exact constants for the Lean cycle-length chain (experiments/lean-cycles/PLAN.md).

Run: python3 constants.py   (standard library only; all decisions use Fractions, floats are for display).

What it checks
  1. Rational enclosures of ln 2 and ln 3 from the atanh series with an explicit geometric tail.
  2. For each verification cutoff X0, the simplest fraction L/K in the open window
     (log2 3, log2 3 + eta), eta = ln(1 + 1/(3 X0)) / ln 2.  A cycle with all elements >= X0 has
     0 < L ln2 - K ln3 <= K ln(1 + 1/(3 X0)) < K/(3 X0), so L/K lies in that window, and the simplest
     fraction of an interval has the least numerator and the least denominator of all its fractions.
  3. The Farey-bracket certificates used in the Lean plan (same shape as cycles.py in W10), each
     checked with interval arithmetic, and the least number of decimal digits of ln2, ln3 that
     still certifies all of them.
"""
from fractions import Fraction as F

UNIT = 2**60


def atanh_sum(t, n):
    """lower = sum_{j<n} t^(2j+1)/(2j+1); upper adds the geometric tail bound."""
    s = sum(t**(2*j+1) / (2*j+1) for j in range(n))
    tail = t**(2*n+1) / ((2*n+1) * (1 - t*t))
    return s, s + tail


def ln_bounds(n2=40, n32=30):
    # ln 2 = 2 atanh(1/3);  ln(3/2) = 2 atanh(1/5);  ln 3 = ln 2 + ln(3/2)
    a, b = atanh_sum(F(1, 3), n2)
    c, d = atanh_sum(F(1, 5), n32)
    return 2*a, 2*b, 2*a + 2*c, 2*b + 2*d


L2, U2, L3, U3 = ln_bounds()
assert U2 - L2 < F(1, 10**38) and U3 - L3 < F(1, 10**38)
TH_LO, TH_HI = L3 / U2, U3 / L2          # log2 3 enclosure


def cmp_theta(p, q, l2=None, u2=None, l3=None, u3=None):
    """sign of p/q - log2 3, certified: +1 if p ln2 > q ln3, -1 if <, error if undecided."""
    l2, u2, l3, u3 = l2 or L2, u2 or U2, l3 or L3, u3 or U3
    if p*l2 > q*u3:
        return 1
    if p*u2 < q*l3:
        return -1
    raise ValueError('precision too low for %d/%d' % (p, q))


def convergents(n):
    """continued fraction of log2 3 (from the enclosure) and its convergents."""
    lo, hi = TH_LO, TH_HI
    cf, out = [], []
    h0, h1, k0, k1 = 0, 1, 1, 0
    for _ in range(n):
        a = lo.numerator // lo.denominator
        if a != hi.numerator // hi.denominator:
            break
        cf.append(a)
        h0, h1 = h1, a*h1 + h0
        k0, k1 = k1, a*k1 + k0
        out.append((h1, k1))
        lo, hi = 1/(hi - a), 1/(lo - a)
    return cf, out


def simplest_in(lo_test, hi_test):
    """Stern-Brocot descent: least-denominator fraction x with lo_test(x) and hi_test(x) true,
    where lo_test(p, q) = 'p/q > lower end', hi_test(p, q) = 'p/q < upper end'.
    Descends in runs (needed: the path to log2 3 has partial quotients up to 55)."""
    a, b, c, d = 0, 1, 1, 0          # a/b < x < c/d
    while True:
        p, q = a + c, b + d
        if not lo_test(p, q):         # mediant too small: move left end right, in a run
            k = 1
            while not lo_test(a + (k*2)*c, b + (k*2)*d) and (k*2) < 10**15:
                k *= 2
            lo_k, hi_k = k, 2*k       # largest j with mediant a+jc not above lower end
            while hi_k - lo_k > 1:
                m = (lo_k + hi_k)//2
                if lo_test(a + m*c, b + m*d):
                    hi_k = m
                else:
                    lo_k = m
            a, b = a + lo_k*c, b + lo_k*d
        elif not hi_test(p, q):       # mediant too big: move right end left, in a run
            k = 1
            while not hi_test(c + (k*2)*a, d + (k*2)*b) and (k*2) < 10**15:
                k *= 2
            lo_k, hi_k = k, 2*k
            while hi_k - lo_k > 1:
                m = (lo_k + hi_k)//2
                if hi_test(c + m*a, d + m*b):
                    hi_k = m
                else:
                    lo_k = m
            c, d = c + lo_k*a, d + lo_k*b
        else:
            return p, q


def ln1p_bounds(x):
    """x - x^2/2 < ln(1+x) < x for 0 < x < 1."""
    return x - x*x/2, x


def window_min(X0):
    """Least (L, K) with 0 < L ln2 - K ln3 < K ln(1 + 1/(3 X0)).  Certified both ways:
    'inside' uses the strict upper cap K/(3X0) (a necessary condition for a cycle), so every
    cycle's ratio lies in the returned interval; we also report whether the minimal fraction
    survives the exact cap (lower bound x - x^2/2), i.e. whether the method cannot do better."""
    cap = F(1, 3*X0)
    def above(p, q):              # certified p/q > log2 3
        return cmp_theta(p, q) > 0
    def below_cap(p, q):          # NOT certainly excluded by p ln2 - q ln3 < q/(3X0)
        return p*L2 - q*U3 < q*cap
    p, q = simplest_in(above, below_cap)
    # the fraction is admitted even by the exact log cap?
    exact_lo, _ = ln1p_bounds(cap)
    survives_exact = p*U2 - q*L3 < q*exact_lo
    budget = F(q) / (3*(p*L2 - q*U3))   # largest minimum this ratio allows, upper estimate
    return p, q, survives_exact, budget


def bracket(a, b, p, q, X0, l2=L2, u2=U2, l3=L3, u3=U3):
    """The certificate of cycles.py, for a cycle whose elements are all >= X0:
      (i)   a/b < log2 3 < p/q and p b - a q = 1 (Farey neighbours)
      (ii)  for K < b+q any ratio L/K > p/q has L ln2 - K ln3 >= K (ln2/(q(b+q)) + delta/q) > K/(3X0)
      (iii) for K >= b+q, L > K log2 3 forces L >= a+p.
    Returns the list of inequality margins (all must be > 0)."""
    m = []
    m.append(p*b - a*q == 1)
    m.append(b*l3 - a*u2 > 0)             # a ln2 < b ln3
    m.append(p*l2 - q*u3 > 0)             # p ln2 > q ln3
    m.append((F(p, q) + F(1, q*(b+q)))*l2 - u3 - F(1, 3*X0) > 0)
    m.append((b+q)*l3 - (a+p-1)*u2 > 0)   # (a+p-1) ln2 < (b+q) ln3
    return all(m), m


def min_digits(certs, exclusions=()):
    """least d such that enclosures ln2, ln3 of width 10^-d certify every bracket, and every
    exclusion (p, q, X0): p ln2 - q ln3 >= q/(3 X0)."""
    for dgt in range(10, 60):
        w = F(1, 10**dgt)
        l2 = F(int(L2 * 10**dgt), 10**dgt)         # truncation: l2 <= ln2 < l2 + w
        l3 = F(int(L3 * 10**dgt), 10**dgt)
        if (all(bracket(*c, l2=l2, u2=l2 + w, l3=l3, u3=l3 + w)[0] for c in certs)
                and all(p*l2 - q*(l3 + w) >= F(q, 3*X0) for p, q, X0 in exclusions)):
            return dgt
    return None


if __name__ == '__main__':
    cf, conv = convergents(30)
    print('log2 3 =', float(TH_LO), ' cf =', cf[:26])
    print('upper convergents/semiconvergents used below are Farey neighbours of the lower ones.')

    cuts = [('2^71 (Barina 2025 paper)', 2**71), ('2075*2^60 (C06)', 2075*UNIT),
            ('3*2^69 (Hercher Cor. 29 input)', 3*2**69), ('3780*2^60', 3780*UNIT),
            ('3781*2^60', 3781*UNIT), ('2^72', 2**72), ('44246*2^60', 44246*UNIT),
            ('28955*2^60 (N13)', 28955*UNIT), ('44247*2^60', 44247*UNIT)]
    print('\nLeast ratio L/K admitted by 0 < L ln2 - K ln3 < K/(3 X0)  [L = period, K = odd steps]')
    for name, X0 in cuts:
        p, q, ex, bud = window_min(X0)
        print('  X0 = %-30s L >= %-15d K >= %-15d budget %.4f*2^60  also admitted by exact cap: %s'
              % (name, p, q, float(bud/UNIT), ex))

    # budgets of the relevant upper fractions (largest cycle minimum each ratio permits)
    print('\nBudget M_max(p/q) = q/(3(p ln2 - q ln3)) in units of 2^60')
    for p, q in [(114208327604, 72057431991), (217976794617, 137528045312),
                 (1411629234715, 890638885193)]:
        assert cmp_theta(p, q) > 0
        print('  %d/%d : %.4f' % (p, q, float(F(q, 3*(p*L2 - q*U3))/UNIT)))

    # Certificates used in the Lean plan
    CERT_A = (103768467013, 65470613321, 114208327604, 72057431991, 2075*UNIT)
    CERT_C = (1193652440098, 753110839881, 217976794617, 137528045312, 28955*UNIT)
    for name, c in [('A (X0 = 2075*2^60)', CERT_A), ('C (X0 = 28955*2^60)', CERT_C)]:
        ok, m = bracket(*c)
        print('\nbracket', name, 'ok =', ok)
        a, b, p, q, X0 = c
        print('   b+q =', b+q, '  a+p =', a+p)
        gap = (F(p, q) + F(1, q*(b+q)))*L2 - U3
        print('   gap / (1/(3X0)) = %.6f' % float(gap*3*X0))
        delta = p*L2 - q*U3
        print('   delta = p ln2 - q ln3 = %.6e ; p/q admitted (delta < q/(3X0)): %s'
              % (float(delta), (p*U2 - q*L3) < F(q, 3*X0)))
        assert ok
    # outcome of bracket A: K < b+q forces L/K = p0/q0, i.e. K = t q0, L = t p0
    a, b, p0, q0, _ = CERT_A
    P, Q = a + p0, b + q0
    assert (P, Q) == (217976794617, 137528045312)
    H = 137500000000          # Hercher Cor. 29: K >= 1.375e11
    assert q0 < H < Q < 2*q0
    print('\nHercher layer: q0 < 137500000000 < Q < 2 q0 :', q0 < H < Q < 2*q0)
    a2, b2, P2, Q2, _ = CERT_C
    assert 6*Q < b2 + Q < 7*Q and a2 + P == 1411629234715
    print('N13 layer: K < b\'+Q = %d < 7Q, so only t = 1..6 multiples of P/Q remain' % (b2 + Q))

    # D: bracket C at X0 = 44247*2^60, where in addition the ratio P/Q itself is excluded:
    # P ln2 - Q ln3 >= Q/(3 X0), so L = tP, K = tQ gives L ln2 - K ln3 = t delta >= K/(3 X0).
    CERT_D = (1193652440098, 753110839881, 217976794617, 137528045312, 44247*UNIT)
    ok, m = bracket(*CERT_D)
    excl = CERT_D[2]*L2 - CERT_D[3]*U3 >= F(CERT_D[3], 3*CERT_D[4])
    print('\nbracket D (X0 = 44247*2^60, no counting) ok =', ok, ' P/Q excluded:', excl,
          ' => L >=', CERT_D[0] + CERT_D[2])
    assert ok and excl
    # How far down can X0 go for each bracket (gap condition only)?
    for name, c in [('A', CERT_A), ('C', CERT_C), ('D', CERT_D)]:
        a, b, p, q, _ = c
        gap = (F(p, q) + F(1, q*(b+q)))*L2 - U3
        print('  bracket %s valid for every X0 >= %.2f*2^60' % (name, float(1/(3*gap)/UNIT)))

    # The same certificates in log2-3 form: only theta = log2 3 needs high precision; ln 2 enters
    # only through 1/(3 X0 ln 2), where Mathlib's Real.log_two_gt_d9 (0.6931471803 < ln 2) suffices.
    LN2_LO = F(6931471803, 10**10)
    def bracket_theta(a, b, p, q, X0, tlo, thi):
        return (p*b - a*q == 1 and F(a, b) < tlo and thi < F(p, q)
                and F(p, q) + F(1, q*(b+q)) - thi > 1/(3*X0*LN2_LO)
                and F(a+p-1, b+q) < tlo)
    for dg in range(20, 40):
        tlo = F(int(TH_LO*10**dg), 10**dg)
        if all(bracket_theta(*c, tlo, tlo + F(1, 10**dg)) for c in [CERT_A, CERT_C, CERT_D]):
            print('  theta-form: log2 3 to %d decimals plus Real.log_two_gt_d9 certifies A, C, D' % dg)
            break

    print('  A and C alone need %d digits' % min_digits([CERT_A, CERT_C]))
    d = min_digits([CERT_A, CERT_C, CERT_D], [(217976794617, 137528045312, 44247*UNIT)])
    print('\nLeast decimal digits of ln2 and ln3 (enclosure width 10^-d) certifying A, C and D:', d)
    # terms of the series for a given precision
    for target in (d, 30, 40):
        w = F(1, 10**target)
        n2 = next(n for n in range(1, 200) if 2*(atanh_sum(F(1, 3), n)[1] - atanh_sum(F(1, 3), n)[0]) < w)
        n5 = next(n for n in range(1, 200) if 2*(atanh_sum(F(1, 5), n)[1] - atanh_sum(F(1, 5), n)[0]) < w)
        n_half = next(n for n in range(1, 400) if F(1, 2**n) < w)
        print('  width 1e-%d: atanh(1/3) terms %d, atanh(1/5) terms %d; Mathlib x=1/2 series terms %d'
              % (target, n2, n5, n_half))
    print('ln2 =', str(L2.numerator * 10**40 // L2.denominator))
    print('ln3 =', str(L3.numerator * 10**40 // L3.denominator))
