"""Independent checks of W73 (Sections 2-5) and W72's mean formula.
Exact integer/Fraction arithmetic where the claim is an identity; floating point only for |E e(hX)|."""
import cmath, math, random, sys
from fractions import Fraction
random.seed(20261214)

def fib(k):
    a, b = 0, 1
    for _ in range(k): a, b = b, a + b
    return a

def lift(word):
    """Digit lifting (as in W57/W74): least start R < 8^n and endpoint, replaying 8v'=9v-e."""
    R, V = 0, 0
    for i, e in enumerate(word):
        h = (e - V) % 8          # 9^i = 1 mod 8
        R += h * 8**i
        V += h * 9**i
        assert V % 8 == e
        V = (9*V - e) // 8
    return R, V

def closed(word):
    n = len(word); M = 8**n
    return sum(e * 8**i * pow(9, -i-1, M) for i, e in enumerate(word)) % M

def legal(n):
    out = []
    def rec(w):
        if len(w) == n: out.append(tuple(w)); return
        for e in (0, 1):
            if e == 1 and w and w[-1] == 1: continue
            rec(w + [e])
    rec([]); return out

def randlegal(n):
    w = []
    for _ in range(n):
        e = random.randint(0, 1)
        if w and w[-1] == 1: e = 0
        w.append(e)
    return w

res = {}
# (a) closed form R_n = sum e_i 8^i 9^(-i-1) mod 8^n, and hX = sum e_i theta_i mod 1
bad = 0
for trial in range(300):
    n = random.randint(2, 60); w = randlegal(n)
    R, V = lift(w)
    if R != closed(w): bad += 1
    h = random.randint(1, 10**6)
    lhs = Fraction(h * R, 8**n) % 1
    rhs = sum(Fraction(h * pow(9, -i-1, 8**(n-i)), 8**(n-i)) for i, e in enumerate(w) if e) % 1
    if lhs != rhs: bad += 1
res['a_closed_form_and_phase_sum_mismatches_of_600'] = bad

def theta(h, n, i):
    q = 8**(n-i)
    t = Fraction(h * pow(9, -i-1, q) % q, q)
    return t - 1 if t >= Fraction(1, 2) else t

# (b) 9 theta_{i+1} - 8 theta_i integer; |theta_i| >= 8^-(n-i) unless 8^(n-i) | h
bad_int = bad_low = bad_omit = 0; checked = 0
for trial in range(200):
    n = random.randint(3, 40); h = random.randint(1, 8**random.randint(1, 6))
    th = [theta(h, n, i) for i in range(n)]
    for i in range(n):
        checked += 1
        if i + 1 < n and (9*th[i+1] - 8*th[i]).denominator != 1: bad_int += 1
        omitted = h % 8**(n-i) == 0
        if omitted != (th[i] == 0): bad_omit += 1
        if not omitted and abs(th[i]) < Fraction(1, 8**(n-i)): bad_low += 1
res['b_positions_checked'] = checked
res['b_failures_integer_relation_lowerbound_omission'] = (bad_int, bad_low, bad_omit)

# (c) Section 2: appending k zeros, R_n = R_d + 8^d H with H = -9^(-d) V_d mod 8^k
bad = 0
for trial in range(300):
    d = random.randint(1, 30); k = random.randint(1, 8); w = randlegal(d)
    Rd, Vd = lift(w); Rn, Vn = lift(w + [0]*k)
    H = (-pow(9, -d, 8**k) * Vd) % 8**k
    if Rn != Rd + 8**d * H: bad += 1
    if not (Fraction(H, 8**k) <= Fraction(Rn, 8**(d+k)) < Fraction(H+1, 8**k)): bad += 1
res['c_section2_failures_of_600'] = bad

# (d) Section 3: exact E e(hX) over completions; transfer matrix vs brute force; bound kappa^(b/4)
kappa = 1 - 0.4*(1 - math.cos(math.pi/17))
rho = math.log(8)/math.log(9/8)
def setup(begin, m, final, k):
    d = len(begin) + m + 1; n = d + k
    free = list(range(len(begin), len(begin) + m))
    return d, n, free
def expect(h, begin, m, final, k):
    d, n, free = setup(begin, m, final, k)
    th = [float(theta(h, n, i)) for i in range(n)]
    # state vector indexed by last letter; weights = sum of phases
    vec = {(-1): 1+0j}
    fixed = {i: e for i, e in enumerate(begin)}; fixed[d-1] = final
    for i in range(d, n): fixed[i] = 0
    cnt = {(-1): 1}
    for i in range(n):
        nv, nc = {}, {}
        for last, val in vec.items():
            for e in ((fixed[i],) if i in fixed else (0, 1)):
                if e == 1 and last == 1: continue
                ph = cmath.exp(2j*math.pi*e*th[i])
                nv[e] = nv.get(e, 0) + val*ph; nc[e] = nc.get(e, 0) + cnt[last]
        vec, cnt = nv, nc
    return sum(vec.values())/sum(cnt.values()), sum(cnt.values()), th, n, free
def brute(h, begin, m, final, k):
    d = len(begin) + m + 1; n = d + k; tot = 0; N = 0
    for mid in legal(m):
        w = list(begin) + list(mid) + [final]
        if any(w[i] == 1 and w[i+1] == 1 for i in range(d-1)): continue
        R, _ = lift(w + [0]*k)
        tot += cmath.exp(2j*math.pi*h*R/8**n); N += 1
    return tot/N, N
maxdiff = 0
for begin in ([], [1], [0, 1, 0, 0, 1]):
    for final in (0, 1):
        for h in (1, 3, 5, 8, 11):
            a, N1, *_ = expect(h, begin, 12, final, 2); b, N2 = brute(h, begin, 12, final, 2)
            assert N1 == N2
            maxdiff = max(maxdiff, abs(a-b))
res['d_transfer_vs_bruteforce_maxdiff'] = maxdiff

def useful(th, n, free, h):
    # interior centers strictly inside the free block, non-omitted, |theta| >= 1/17
    lo, hi = free[0], free[-1]
    return [i for i in range(lo+1, hi) if h % 8**(n-i) and abs(th[i]) >= 1/17]
viol = 0; worst = 0; runviol = 0; minb = {}
cntviol = 0
for m in (20, 40, 80, 160):
    for begin in ([], [1, 0, 1], [0]*7 + [1]):
        for final in (0, 1):
            for k in (1, 3):
                for h in range(1, m+1):
                    E, N, th, n, free = expect(h, begin, m, final, k)
                    if h == 1 and N < 2**((m-1)//2): cntviol += 1
                    b = len(useful(th, n, free, h))
                    minb[m] = min(minb.get(m, 10**9), b)
                    bound = kappa**(b/4)
                    if abs(E) > bound + 1e-12: viol += 1
                    worst = max(worst, abs(E)/bound)
                    # run-length bound for maximal runs of small non-omitted phases inside the word
                    i = n - 1
                    while i >= 0:
                        if h % 8**(n-i) == 0 or abs(th[i]) >= 1/17: i -= 1; continue
                        j = i
                        while j - 1 >= 0 and abs(th[j-1]) < 1/17: j -= 1
                        L = i - j + 1
                        if L > 1 + rho*(n-i) + 1e-9: runviol += 1
                        i = j - 1
res['d_bound_violations'] = viol
res['d_max_ratio_|E|/kappa^(b/4)'] = worst
res['d_completion_count_below_2^floor((m-1)/2)'] = cntviol
res['e_run_length_bound_violations'] = runviol
res['e_min_useful_centers_over_h<=m_by_m'] = minb

# (g) constants
delta = -math.log(kappa)/(4*math.log(1+rho))
phi = (1+5**.5)/2
res['g_rho_kappa_delta'] = (rho, kappa, delta)
res['g_crossing_logphi_over_log(8/phi)'] = math.log(phi)/math.log(8/phi)
res['g_mean_C(37,12)_C(38,12)_C(38,2)'] = ((fib(51)-fib(14))/8**12, (fib(52)-fib(14))/8**12, (fib(42)-fib(4))/8**2)
res['g_m_needed_for_one_digit_k=1_in_range'] = '8^10000'
res['g_m_where_m^-delta_falls_below_1/2'] = 'about 10^%.0f' % (math.log(2)/delta/math.log(10))
res['g_square_root_barrier_j/d'] = 0.5*math.log(phi)/math.log(8)
for k, v in res.items(): print(k, v)
