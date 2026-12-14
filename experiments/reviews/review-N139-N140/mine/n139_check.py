"""Independent checks of N139 (finite image bound). Light compute, < 1 min."""
import math, random
from fractions import Fraction as F

q = math.log(2)/math.log(3)
alpha = -q*math.log2(q)-(1-q)*math.log2(1-q)
lam = math.log2(q/(1-q))
print(f"q={q:.9f} alpha={alpha:.9f} lambda={lam:.9f} alpha-1/2-lambda/8={alpha-0.5-lam/8:.6f}")
assert abs(alpha-0.949956) < 5e-7 and 0 < lam < 1 and alpha-0.5-lam/8 > 0

# 1. Word weight identity: q^A (1-q)^(k-A) = 2^(-alpha k + lambda u), u = A - qk
for k, A in [(10, 3), (50, 40), (200, 126)]:
    lhs = A*math.log2(q)+(k-A)*math.log2(1-q)
    rhs = -alpha*k + lam*(A-q*k)
    assert abs(lhs-rhs) < 1e-9
print("word-weight identity ok")

# 2. Child cost sum and growth of r
def d(j, k, r):
    m = min(j, k-j)
    return 10 + r//8 + math.ceil(4*math.log2(1+m))
worst = 0
for k in [2, 3, 10, 100, 1000, 20000]:
    for r in [0, 1, 7, 8, 100]:
        s = sum(2**(-d(j, k, r)/2) for j in range(1, k+1))
        worst = max(worst, s)
        assert all(r + d(j, k, r) >= 9*r/8 + 9 - 1e-12 for j in range(1, k+1))
print(f"max child relative cost over tested (k,r): {worst:.5f}  (claimed < 0.11)")
assert worst < 0.11

# 3. Depth of recursion vs the step budget L
for n in [2, 10, 100, 10**4, 10**6]:
    r, lev = 0, 0
    while r < n/2:
        r = math.floor(9*r/8 + 9); lev += 1
    L = n*(2+math.ceil(math.log(n)/math.log(9/8)))
    assert n*lev <= L, (n, lev, L)
print("levels*n <= L for n in 2..1e6")

# 4. Leaf: 2^(n-r) <= 2^(alpha n - r/2)/n^1.5 once r >= n/2 (large n)
first = next(n for n in range(2, 1000) if all((n-r) <= alpha*n - r/2 - 1.5*math.log2(n) for r in range((n+1)//2, n+1)))
print("leaf counting fits B_r for all n >=", first)

# 5. Affine bound 2^j T^j(x) <= x 3^A + 3^j - 2^j, and breach => T^j(x) <= 2^(k-d_j)
def T(x): return (3*x+1)//2 if x & 1 else x//2
random.seed(1)
breaches = 0; worst_ratio = 0.0
for k in [120, 200, 400]:
    for r in [0, 16, 40]:
        a = 12 + r/8
        for _ in range(300):
            x = random.randrange(1, 2**k + 1)
            y, A = x, 0
            for j in range(1, k+1):
                A += y & 1; y = T(y)
                assert (2**j)*y <= x*3**A + 3**j - 2**j
                m = min(j, k-j)
                if A - q*j < -a - 4*math.log2(1+m):
                    breaches += 1
                    assert y <= 2**(k - d(j, k, r)), (k, r, j)
print("affine bound and breach implication hold on", breaches, "breach dates")

# 6. Exact count of surviving k-bit words vs (1+r)^2 2^(alpha k + lambda r/8)/k^1.5,
#    and the two-sided lemma P(S_k=u, survive) k^1.5/((1+a)(1+a+u+)).
def surviving(k, r):
    a = 12 + r/8
    cnt = {0: 1}; prob = {0: 1.0}
    for j in range(1, k+1):
        m = min(j, k-j); bar = -a - 4*math.log2(1+m)
        nc, npb = {}, {}
        for A, c in cnt.items():
            for bit in (0, 1):
                B = A + bit
                if B - q*j < bar: continue
                nc[B] = nc.get(B, 0) + c
                npb[B] = npb.get(B, 0.0) + prob[A]*(q if bit else 1-q)
        cnt, prob = nc, npb
    total = sum(cnt.values())
    lem = max(p*k**1.5/((1+a)*(1+a+max(A-q*k, 0))) for A, p in prob.items())
    return total, lem
print(" k   r   log2(count)  ratio_to_bound  max two-sided ratio")
rows = []
for k in [60, 120, 240, 480]:
    for r in [0, 16, 48]:
        tot, lem = surviving(k, r)
        bound = (1+r)**2 * 2**(alpha*k + lam*r/8) / k**1.5
        rows.append((k, r, math.log2(tot), tot/bound, lem))
        print(f"{k:4d} {r:3d} {math.log2(tot):11.3f} {tot/bound:14.5f} {lem:12.5f}")
# (Pre-asymptotic at these k: the ratio still grows. barrier_dp.c follows it to k ~ 2e6, where it levels off.)

# 7. Parity-vector bijection on [1, 2^k] (k <= 16)
for k in range(1, 17):
    seen = set()
    for x in range(1, 2**k + 1):
        y, w = x, 0
        for _ in range(k):
            w = 2*w + (y & 1); y = T(y)
        seen.add(w)
    assert len(seen) == 2**k
print("k-step parity words are distinct on [1,2^k] for k<=16")

# 8. Sign test: the same two ingredients hold for the 3n-1 map U(x) = (3x-1)/2 or x/2,
#    and the image of [1,2^n] after L steps is the union of its three cycles.
def U(x): return (3*x-1)//2 if x & 1 else x//2
for k in range(1, 17):
    seen = set()
    for x in range(1, 2**k + 1):
        y, w = x, 0
        for _ in range(k):
            w = 2*w + (y & 1); y = U(y)
        seen.add(w)
    assert len(seen) == 2**k
for _ in range(2000):
    k = 200; x = random.randrange(1, 2**k + 1); y, A = x, 0
    for j in range(1, k+1):
        A += y & 1; y = U(y)
        assert (2**j)*y <= x*3**A          # additive part is negative for 3n-1
for n in [12, 16]:
    L = n*(2+math.ceil(math.log(n)/math.log(9/8)))
    for name, f in [("3n+1", T), ("3n-1", U)]:
        img = set()
        for x in range(1, 2**n + 1):
            y = x
            for _ in range(L): y = f(y)
            img.add(y)
        print(f"n={n} L={L} {name}: |image| = {len(img)}  (2^(alpha n)/n^1.5 = {2**(alpha*n)/n**1.5:.0f})")
