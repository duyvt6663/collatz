"""Independent check of every constant and inequality in N141 and N142.
Uses decimal.Decimal at 60 digits with its own ln/exp (no Fraction series from the author).
Run: python3 -I indep_constants.py
"""
from decimal import Decimal as Dm, getcontext
import math
getcontext().prec = 60
ln = lambda x: Dm(x).ln()
L2, L3 = ln(2), ln(3)
log2_3 = L3 / L2
p = 2 - log2_3                      # fraction of length-one gaps at zero drift
r = 1 - p
out = {}
# --- N141 constants ---------------------------------------------------------
s = (-p * ln(p) - r * ln(r)) / L3
out['p'] = p; out['s'] = s
Z = lambda t: 1 + t + t*t + t*t*t
avg = lambda t: (t + 2*t*t + 3*t*t*t) / Z(t)
target = r / p
lo, hi = Dm('0.5'), Dm('1.5')
for _ in range(200):
    mid = (lo + hi) / 2
    if avg(mid) < target: lo = mid
    else: hi = mid
t = lo
v = (p * ln(Z(t)) - r * ln(t)) / L3
out['t*'] = t; out['v'] = v; out['tZ(t*)'] = t * Z(t)
assert Dm('0.92999934') < t < Dm('0.92999935')
assert abs(s - Dm('0.61772442')) < Dm('1e-8'), s
assert abs(v - Dm('0.52247827')) < Dm('1e-8'), v
# v really is the minimum over t of p ln Z(t) - (1-p) ln t (Legendre / entropy of 2222-avoiding words)
f = lambda tt: (p * ln(Z(tt)) - r * ln(tt)) / L3
for dt in ['0.01', '0.001', '-0.001', '-0.01']:
    assert f(t + Dm(dt)) > v
for w, name in [(s, 's'), (v, 'v')]:
    assert w > Dm('0.5')
    assert w - Dm(1)/4 - Dm(2)/16 > 0, name                 # survivor sum vs D_r
    assert 1 - w - Dm(9)/16 < 0, name                        # stopping rule r >= 3n/4
lam_s = ((r / p).ln()) / L2
lam_v = ((t * Z(t)).ln()) / L2
out['lambda_s'] = lam_s; out['lambda_v'] = lam_v
assert 0 < lam_s < 2 and 0 < lam_v < 2
# child allowance: sum_j 2^{-d_j/4}, d_j = 24+floor(r/16)+ceil(8 log2(1+m_j)), m_j=min(j,k-j), j=1..k
def child_sum(k, rr=0):
    tot = 0.0
    for j in range(1, k + 1):
        m = min(j, k - j)
        d = 24 + rr // 16 + math.ceil(8 * math.log2(1 + m))
        tot += 2 ** (-d / 4)
    return tot
worst = max(child_sum(k) for k in range(1, 3000))
out['max child sum (r=0)'] = worst
assert worst < 0.06
out['claimed bound 2*2^-6*pi^2/6'] = 2 * 2**-6 * math.pi**2 / 6
# the charge threshold implies the scale drop d_j (integer check)
for rr in range(0, 2000):
    for m in range(0, 2000, 7):
        drop = 26 + rr / 16 + 8 * math.log2(1 + m)
        d = 24 + rr // 16 + math.ceil(8 * math.log2(1 + m))
        assert drop >= d - 1e-12
# barrier parameter a = 45 + r/16 covers the letter barrier 26 + r/16 plus the block conversion
# log2(1+4m) <= 2 + log2(1+m) -> +16, plus < 1 for the dummy letter: 26+16+1 = 43 <= 45
assert 26 + 16 + 1 <= 45
# history budget: depth of the recursion tree vs L/n = 2 + ceil(log_{17/16} n)
for n in [10**2, 10**3, 10**4, 10**5, 10**6, 10**9]:
    rr, depth = 0.0, 0
    while rr < 0.75 * n:
        rr = rr * 17 / 16 + 23; depth += 1
    budget = 2 + math.ceil(math.log(n) / math.log(17 / 16))
    assert depth + 1 <= budget, (n, depth, budget)
    out[f'depth n={n}'] = (depth, budget)
# --- N142 constants ---------------------------------------------------------
tt, u = Dm(3) / 2, Dm(7) / 10
vv = 1 / (tt * Z(tt))
assert vv == Dm(16) / 195
C0 = (-ln(tt) - p * ln(vv)) / L3
U = (ln(1 + u) - p * ln(u)) / L3
D = ln(u / vv) / L3
out.update(C0=C0, U=U, D=D, U_minus_D100=U - D / 100)
assert C0 < Dm('0.576') < U and U - D / 100 < Dm('0.599')
e_start = Dm('0.475') * 2 / log2_3
e_merge = Dm('0.596') * (1 + Dm('0.01') / log2_3)
out.update(e_start=e_start, e_merge=e_merge)
assert e_start < Dm('0.5998') and e_merge < Dm('0.5998')
# slack to 0.5998 for each term
out['slack start'] = Dm('0.5998') - e_start
out['slack merge'] = Dm('0.5998') - e_merge
out['slack exceptions'] = Dm('0.599') - (U - D / 100)
out['slack one-occurrence'] = Dm('0.5998') - C0
# the weights of a block 2^a 1 sum to one: sum_a v t^(a+1) = 1
assert sum(vv * tt ** (a + 1) for a in range(4)) == 1
# least premise exponent the proof could reach with these constants: max of the four exponents
out['binding exponent'] = max(e_start, e_merge, U - D / 100, C0)
for k_, val in out.items():
    print(f'{k_:28s} {val if not isinstance(val, Dm) else format(val, ".12f")}')
print('all independent constant checks passed')
