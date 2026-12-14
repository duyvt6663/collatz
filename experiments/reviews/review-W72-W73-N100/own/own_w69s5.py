"""W69 section 5: check the bookkeeping behind alpha(1-h) <= g + s_+ + alpha(-s)_+/beta (fixed start, x = 0),
its consequences, and its agreement with review-W68-W69-N97 section 3. Pure arithmetic on a grid."""
import math, itertools
a = math.log(8)/math.log(9); b = 1 - a
pos = lambda z: max(z, 0.0)
def case_analysis(h, g, s, x=0.0):
    # t/n from the least t with lambda^t A >= nB, log9 A/n -> s + x;  m/n = 1 - h - t/n
    tn = pos(-(s + x))/b
    mn = 1 - h - tn
    if mn <= 0: return True                      # window exhausted: nothing to contradict
    zt = pos(s + x)                              # limsup log9|z_t|/n (t=0: A+B; t>0: minimality)
    return -a*mn + zt + g >= -1e-12              # lemma: normalized log of the product bound is not negative
def display(h, g, s, x=0.0):
    return a*(1-h) <= g + pos(s+x) + a*pos(-(s+x))/b + 1e-12
mism = 0; n = 0
grid = [i/40 for i in range(41)]
for h, g in itertools.product(grid, grid):
    for k in range(41):
        s = -a*h + (a*h + b*h)*k/40               # s ranges over [-alpha h, beta h]
        for x in (0.0, 0.1, 0.3):
            n += 1
            if case_analysis(h, g, s, x) != display(h, g, s, x): mism += 1
print('grid points', n, 'case analysis vs display mismatches', mism)
# consequences at x = 0
fine = [i/2000 for i in range(2001)]
worst = min(h for h in fine if any(display(h, 0.0, b*h*k/50) for k in range(51)))
print('s in [0, beta h], g = 0: least h for which some s >= 0 satisfies the display', worst, 'alpha =', round(a, 6))
print('s = 0 exactly, g = 0: least h', min(h for h in fine if display(h, 0.0, 0.0)), '(= 1 - g/alpha)')
viol = sum(1 for h, g in itertools.product(grid, grid) if display(h, g, 0.0) and h < a - g - 1e-9)
print('s = 0 and h < alpha - g yet display holds:', viol)
# with s = -sigma: display <=> h >= 1 - g/alpha - sigma/beta (review section 3)
mm = 0
for h, g in itertools.product(grid, grid):
    for sig in [i/200 for i in range(0, 60)]:
        if sig > a*h: continue
        lhs = display(h, g, -sig); rhs = h >= 1 - g/a - sig/b - 1e-12
        mm += lhs != rhs
print('display vs h >= 1 - g/alpha - sigma/beta mismatches', mm)
# weakest case s = -alpha h gives back W69's original bound h >= beta(1 - g/alpha)
mm = 0
for h, g in itertools.product(grid, grid):
    mm += display(h, g, -a*h) != (h >= b*(1 - g/a) - 1e-12)
print('s = -alpha h vs original h >= beta(1-g/alpha) mismatches', mm)
print('constants alpha beta', round(a, 6), round(b, 6), 'beta(1-0.1/alpha)', round(b*(1-0.1/a), 6))
