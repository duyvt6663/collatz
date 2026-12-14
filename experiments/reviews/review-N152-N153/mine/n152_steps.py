# Checks of the finite ingredients of N152 (finite low-state bound, word weights, corrections),
# for both signs (3n+1: s=+1, mirror 3n-1: s=-1).
import math, random, itertools
random.seed(152)
ln2, ln3 = math.log(2), math.log(3)
q = ln2/ln3; r = 1-q; h = -q*math.log(q)-r*math.log(r)
def T(x, s): return (3*x+s)//2 if x % 2 else x//2
def coeff(w, s):
    # 2^k T^k(x) = 3^A x + s*C(w)
    c = 0
    for i, b in enumerate(w):
        if b: c = 3*c + 2**i
    return s*c
# 1. additive term bound C(w) <= 3^k - 2^k (all-odd recurrence), and the affine formula itself
for k in range(1, 15):
    mx = max(coeff(w, 1) for w in itertools.product((0, 1), repeat=k))
    assert mx == 3**k - 2**k, k
for s in (1, -1):
    for _ in range(3000):
        k = random.randint(1, 60); x = random.randint(1, 2**80)
        y = x; w = []
        for _ in range(k):
            w.append(y % 2); y = T(y, s)
        assert 2**k*y == 3**sum(w)*x + coeff(w, s)
print("1. 2^k T^k x = 3^A x + s C(w), max C(w) = 3^k-2^k (k<=14), both signs: ok")
# 2. words with >= qk-2 ones: count <= (q/r)^2 e^{hk}
worst = 0
for k in range(1, 400):
    cnt = sum(math.comb(k, A) for A in range(k+1) if A >= q*k-2)
    worst = max(worst, cnt/math.exp(h*k))
print("2. max over k<400 of #{words with >= qk-2 ones}/e^{hk} = %.3f  (claimed O(1); bound (q/r)^2 = %.3f)" % (worst, (q/r)**2))
# 3. fewer than qk-2 ones: T^k x <= Y/9 + (3/2)^k <= Y/2 once Y large; find the smallest k where it holds for all Y in (2^(k-1),2^k]
first = None
for k in range(1, 200):
    Ymin = 2**(k-1)
    if Ymin/9 + 1.5**k <= Ymin/2:
        if first is None: first = k
    else:
        first = None
print("3. Y/9+(3/2)^k <= Y/2 for all Y in (2^(k-1),2^k] holds for every k >= %d" % first)
for _ in range(20000):
    k = random.randint(first, 120); Y = random.randint(2**(k-1)+1, 2**k); x = random.randint(1, Y)
    y = x; A = 0
    for _ in range(k):
        A += y % 2; y = T(y, 1)
    if A < q*k-2: assert y <= Y/2
print("   random check of T^k x <= Y/2 when A < qk-2 (k>=%d, x<=Y<=2^k): ok" % first)
# 4. word log-probability identity: ln(q^A r^(k-A)) = -hk + S_k ln(q/r)/ln3, S_k = A ln3 - k ln2
for _ in range(1000):
    k = random.randint(1, 500); A = random.randint(0, k)
    lhs = A*math.log(q) + (k-A)*math.log(r)
    S = A*ln3 - k*ln2
    assert abs(lhs - (-h*k + S*math.log(q/r)/ln3)) < 1e-8*k
print("4. word log-probability identity: ok;  ln(q/r)/ln3 = %.4f > 0 (so S_k >= -t-1 gives -hk - O(t))" % (math.log(q/r)/ln3))
# 5. corrections: ln T^j x - ln x - S_j = sum over odd steps of ln(1 + s/(3x_i)), sign = s, size <= sum 1/(3x_i)*(1+..)
for s in (1, -1):
    for _ in range(500):
        x = random.randint(2**40, 2**41) | 1; k = 100
        from fractions import Fraction as Fr
        y = x; A = 0; prod = Fr(1); bound = 0.0
        for j in range(k):
            if y % 2:
                prod *= Fr(3*y + s, 3*y); bound += 1/(3*y) + 1/(3*y)**2; A += 1
            y = T(y, s)
        ratio = Fr(2**k * y, 3**A * x)      # = exp(actual growth - S_k)
        assert ratio == prod and (ratio >= 1) == (s == 1)
        lr = math.log(ratio.numerator) - math.log(ratio.denominator)
        assert abs(lr) <= bound + 1e-12
print("5. log growth = S_j + corrections, corrections >= 0 for 3n+1 and <= 0 for 3n-1, |corr| <= sum 1/(3x)+..: ok")
# 6. stopping rule arithmetic: steps O(sqrt w) and the loss exp(-O(sqrt w ln w)) vs the low-cutoff count exp(-beta w^(4/5))
beta = h/ln2
for L10 in (10**3, 10**6, 10**9, 10**12):
    L = L10*math.log(10); w = L**(1/3); t = math.sqrt(w)
    D = 2.4
    steps = math.ceil((D*w + 2*w**0.8)/t)
    loss = steps*3*math.log(L)          # each step loses at most a factor L^3
    low = beta*w**0.8                   # log of N/G(low cutoff)
    print("6. N=1e%d: w=%.1f steps=%d  log-loss %.1f  vs  beta w^(4/5) = %.1f  -> %s" % (L10, w, steps, loss, low, "contradiction available" if loss < low else "not yet (asymptotic only)"))
w = 10.0
while True:
    t = math.sqrt(w); steps = math.ceil((2.4*w + 2*w**0.8)/t); loss = steps*3*math.log(w**3)
    if loss < 0.5*beta*w**0.8: break
    w *= 1.1
print("6'. the low-cutoff step of the stopping rule (as written, D=2.4) first has room to spare at w ~ %.2e, i.e. ln N ~ %.1e" % (w, w**3))
