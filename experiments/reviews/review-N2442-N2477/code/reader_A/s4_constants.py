"""Audit N2442: numeric evaluation of every constant used in sections 2-4 (mpmath, 40 digits)."""
from mpmath import mp, mpf, log, sqrt, floor, ceil, e
mp.dps = 40
alpha = log(3, 2); d = 1 - alpha/2; c = 1/d
print("alpha = %s\nd     = %s\nc=1/d = %s   (draft: 4.81884...)" % (mp.nstr(alpha, 15), mp.nstr(d, 15), mp.nstr(c, 15)))

# --- section 2: d(R-1) - alpha sqrt(uR) > .12 R for R > 400u, u >= 1
def g(R, u): return d*(R-1) - alpha*sqrt(u*R) - mpf('0.12')*R
worst = None
for u in [mpf(1), mpf('1.001'), mpf(2), mpf(5), mpf(50), mpf(1000), mpf(10)**6]:
    for t in [mpf(1), mpf('1.0001'), mpf('1.01'), mpf('1.5'), mpf(2), mpf(10), mpf(1000)]:
        R = 400*u*t
        val = g(R, u)
        assert val > 0
        if worst is None or val/R < worst[0]: worst = (val/R, u, t)
print("min over grid of [d(R-1)-alpha sqrt(uR)-.12R]/R = %s at u=%s, R=400u*%s  (>0 required)"
      % (mp.nstr(worst[0], 6), worst[1], worst[2]))
print("  at the boundary R=400u: margin = (d-.12-alpha/20) R - d = %s*R - %s ; u=1,R=400 gives %s"
      % (mp.nstr(d - mpf('0.12') - alpha/20, 8), mp.nstr(d, 6), mp.nstr(g(mpf(400), mpf(1)), 8)))
print("  the inequality with R=400u exactly needs R > d/(d-.12-alpha/20) = %s, i.e. u > %s (so u>=1 is ample;"
      % (mp.nstr(d/(d - mpf('0.12') - alpha/20), 8), mp.nstr(d/(d - mpf('0.12') - alpha/20)/400, 6)))
print("  it FAILS without a lower bound on u: u=0.05,R=20.0001 gives %s)" % mp.nstr(g(mpf('20.0001'), mpf('0.05')), 6))
# best possible contraction: sup gamma with d - alpha/20 > gamma
print("  limiting rate as R->inf at R=400u: d - alpha/20 = %s (so .12 is legitimate; .128 would not be for all R)"
      % mp.nstr(d - alpha/20, 8))

# --- geometric sums
print("b/(1-.88) = %s b  (< 9b, and < 12b so tests available)" % mp.nstr(1/(1-mpf('0.88')), 8))
K = alpha/(1 - sqrt(mpf('0.88')))
print("alpha/(1-sqrt(.88)) = %s  (< 26 required)" % mp.nstr(K, 10))
assert K < 26
print("tau <= 8.34b so tau/3 <= %s b < 4b ; number of dates with d i < b: <= c b + 1 = %s b + 1"
      % (mp.nstr(1/(1-mpf('0.88'))/3, 6), mp.nstr(c, 6)))

# --- "in particular": u = eps^2 b/1600
print("E/b -> 26*sqrt(1/1600)*eps + (402/1600)*eps^2 = %s eps + %s eps^2 ; at eps=1: %s (<1 required)"
      % (mp.nstr(26/sqrt(mpf(1600)), 6), mp.nstr(mpf(402)/1600, 6), mp.nstr(26/sqrt(mpf(1600)) + mpf(402)/1600, 6)))
print("exceptional exponent: 2u/b = eps^2/800 > eps^2/900, leaving Y^(-eps^2/7200) to absorb b^6")
def Efun(b, u): return 26*sqrt(b*u) + 402*u + log((12*b+1)*(2+8*b), 2)
for eps in (mpf(1), mpf('0.5'), mpf('0.1')):
    # smallest b (power-of-10 grid) with E <= eps*b and b^6 2^{-2u} <= 2^{-eps^2 b/900}
    b = mpf(10)
    while True:
        u = eps**2*b/1600
        ok1 = Efun(b, u) <= eps*b and u >= 1
        ok2 = 6*log(b, 2) - 2*u <= -eps**2*b/900
        if ok1 and ok2: break
        b *= mpf('1.25')
    print("  eps=%s: E<=eps*b, u>=1 and b^6 2^-2u <= Y^(-eps^2/900) all hold from about b = %s" % (eps, mp.nstr(b, 4)))

# --- explicit constant in the exceptional count, per the draft's own steps
def exceptional_bound_over_Y(b, u):
    pairs = (12*b+1)*(12*b+2)/2
    bad = pairs*2*b*(3+4*b)*(1+4*b)*e**(-2*u)                     # section 1
    taumax = floor(b/(1-mpf('0.88')))
    E2 = sum((i+1) for i in range(int(taumax)+1))*(1+4*b)*mpf(2)**(-2*u)   # small joint group, i<=tau
    E3 = (taumax+1)**2*(1+4*b)*mpf(2)**(-2*u)                      # triples
    ndates = floor(c*b)+1
    E4 = 2*bad*ndates                                              # groups with N_i(y)>2U
    return bad, E2, E3, E4
for b in (1, 10, 100, 10**4, 10**6):
    bad, E2, E3, E4 = exceptional_bound_over_Y(mpf(b), mpf(0))
    tot = bad+E2+E3+E4
    print("  b=%-8d (bad,E2,E3,E4)/b^(5,3,3,6) = %s, %s, %s, %s ; total/(b^6) = %s  [times 2^-2u Y]"
          % (b, mp.nstr(bad/mpf(b)**5, 5), mp.nstr(E2/mpf(b)**3, 5), mp.nstr(E3/mpf(b)**3, 5),
             mp.nstr(E4/mpf(b)**6, 5), mp.nstr(tot/mpf(b)**6, 6)))

# --- where is the theorem non-vacuous?  need E < b and exceptional bound < Y
def nonvac(b):
    b = mpf(b)
    bad, E2, E3, E4 = exceptional_bound_over_Y(b, mpf(0))
    # smallest u with (bad+E4) e^{-2u} + (E2+E3) 2^{-2u} < 1 : bisection
    lo, hi = mpf(1), b
    f = lambda u: (bad+E4)*e**(-2*u) + (E2+E3)*mpf(2)**(-2*u)
    if f(hi) >= 1: return None
    for _ in range(200):
        mid = (lo+hi)/2
        if f(mid) < 1: hi = mid
        else: lo = mid
    return hi, Efun(b, hi)
for b in (10**3, 10**4, 3*10**4, 5*10**4, 6*10**4, 7*10**4, 10**5, 10**6):
    r = nonvac(b)
    if r is None: print("  b=%d: no u<=b makes the explicit exceptional bound < Y" % b); continue
    u, E = r
    print("  b=%-8d smallest u with explicit exceptional bound < Y: u=%s ; then E=%s, E/b=%s %s"
          % (b, mp.nstr(u, 5), mp.nstr(E, 7), mp.nstr(E/b, 4), "(vacuous: E>=b)" if E >= b else "(non-vacuous)"))
bb = mpf(1)
while Efun(bb, 1) >= bb: bb += 1
print("  even ignoring the exceptional count, E(u=1) < b first at b = %s" % mp.nstr(bb, 6))

# --- section 4 arithmetic
for r in (mpf('0.5'), mpf('0.9'), mpf('0.99')):
    eps = (1-r)/2
    print("  r=%s: eps=(1-r)/2=%s ; Y^eps*B <= Y^%s ; exceptional Y^(1-%s) ; claimed exponent 1-(1-r)^2/3600 = %s ; max of the two exponents = %s"
          % (r, eps, mp.nstr(eps+r, 6), mp.nstr(eps**2/900, 6), mp.nstr(1-(1-r)**2/3600, 10),
             mp.nstr(max(eps+r, 1-eps**2/900), 10)))
u5 = lambda b: 5*log(b, 2)
for b in (23, 10**3, 10**6, 10**9):
    b = mpf(b); u = u5(b)
    print("  u=5log b at b=%s: u=%s (1<=u<=b: %s), E=%s, E/sqrt(b log(b+1))=%s, b^6 2^-2u = b^%s"
          % (mp.nstr(b, 3), mp.nstr(u, 5), bool(1 <= u <= b), mp.nstr(Efun(b, u), 6),
             mp.nstr(Efun(b, u)/sqrt(b*log(b+1, 2)), 5), mp.nstr(6 - 10, 3)))
