# Check the W63 Fourier lemma: phases theta_i at the free positions (i = 2 mod 4),
# the lower bound |theta_i| >= 8^-(n-i), the integer relation 9^4 theta_{i+4} - 8^4 theta_i,
# the run bound l <= 1 + rho (n-i)/4, and the product formula against brute force.
import sys, math, cmath, random
from fractions import Fraction
from itertools import product
sys.path.insert(0, '.')
from own1_carries import lift
rho = math.log(8) / math.log(9 / 8)
eta = Fraction(1, 2 * (9**4 + 8**4))

def theta(h, i, n):
    q = 8**(n - i); t = Fraction(h * pow(9, -(i + 1), q) % q, q)
    t -= int(t)
    if t >= Fraction(1, 2): t -= 1
    return t

rng = random.Random(63)
viol = {'lower': 0, 'relation': 0, 'run': 0, 'product': 0}
worst = 0.0
for trial in range(40):
    n = rng.choice([40, 44, 48]); m = rng.choice([4, 8, 12, 16])
    h = rng.choice([1, 2, 3, 7, 8, 64, 100, 511, 4096, rng.randrange(1, 10**6)])
    free = [i for i in range(m, n) if i % 4 == 2]
    th = {i: theta(h, i, n) for i in free}
    for i in free:
        if h % 8**(n - i):
            if abs(th[i]) < Fraction(1, 8**(n - i)): viol['lower'] += 1
        if i + 4 < n and (9**4 * th[i + 4] - 8**4 * th[i]).denominator != 1: viol['relation'] += 1
    # runs of small positions (nonzero theta, |theta| < eta), right end i
    small = [i for i in free if th[i] != 0 and abs(th[i]) < eta]
    run = 0; prev = None
    for i in small:
        run = run + 1 if prev is not None and i == prev + 4 else 1
        prev = i
        if run > 1 + rho * (n - i) / 4: viol['run'] += 1
    # brute force over the free bits with a fixed random beginning
    pre = []
    for j in range(m):
        pre.append([1, 0, rng.randrange(2), 0][j % 4])
    tot = 0
    for bits in product((0, 1), repeat=len(free)):
        e = pre[:]; it = iter(bits)
        for j in range(m, n): e.append(next(it) if j % 4 == 2 else [1, 0, None, 0][j % 4])
        R, _, _ = lift(e)
        tot += cmath.exp(2j * math.pi * h * R / 8**n)
    brute = abs(tot) / 2**len(free)
    prod = 1.0
    for i in free: prod *= abs(math.cos(math.pi * th[i]))
    worst = max(worst, abs(brute - prod))
    if abs(brute - prod) > 1e-9: viol['product'] += 1
print('cases 40, violations', viol, 'max |brute - product| = %.2e' % worst)
# how many nonsmall factors appear in practice versus the logarithmic guarantee
for n in (200, 400, 800):
    for h in (1, 3, 8**5 + 1):
        free = [i for i in range(0, n) if i % 4 == 2]
        th = [theta(h, i, n) for i in free]
        b = sum(1 for t in th if t != 0 and abs(t) >= eta)
        logp = sum(math.log(abs(math.cos(math.pi * t))) for t in th)
        print('n %d h %d free %d nonsmall %d (log bound ~%.1f) |E| = exp(%.1f)' % (n, h, len(free), b, math.log(1 + n) / math.log(1 + rho), logp))
