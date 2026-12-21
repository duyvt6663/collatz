# Finite facts behind the Descent package, recomputed independently with Python integers (referee's own code).
import statistics

def S(x): return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1
def v3(u):
    k = 0
    while u % 3 == 0: u //= 3; k += 1
    return k

# 1. the integer comparison behind the direct descent theorem
print('108001^253 < 2^401 * 36000^253:', 108001 ** 253 < 2 ** 401 * 36000 ** 253)

# 2. the two forms of the time bound agree: 3^(floor(n/12)+1) does not divide u  <=>  12*v3(u) <= n
agree = all((u % 3 ** (n // 12 + 1) != 0) == (12 * v3(u) <= n) for u in range(1, 20001) for n in range(0, 121))
print('two forms of the time bound agree for u <= 20000, n <= 120:', agree)

# 3. first date n >= 12*v3(z+1) with 5*K_n(z) <= 3*n, for every z in the two classes below one million
def first_date(z, cap=100000):
    lo = 12 * v3(z + 1); x = z; K = 0
    for n in range(1, cap + 1):
        K += x & 1; x = S(x)
        if n >= lo and 5 * K <= 3 * n: return n
    raise RuntimeError(z)
step_two_ok = True
for cls in (17, 29):
    rows = []
    for z in range(54000, 1000000):
        if z % 36 != cls: continue
        a, b = S(z), S(S(z))
        step_two_ok &= (z < a and b < z and (z & 1) + (a & 1) == 1)
        rows.append((first_date(z), z))
    top = max(n for n, _ in rows)
    print(f'class {cls} mod 36: {len(rows)} starts, median first date {statistics.median(n for n, _ in rows):g}, latest {top} at z={min(z for n, z in rows if n == top)}')
print('every such z rises once, is below itself at step two, with one odd input among the first two:', step_two_ok)

# 4. every eligible m below one million drops below itself no later than the date the theorems give
count = 0; worst_r = 0; ok = True
for m in range(36000, 1000000):
    if m % 4 != 3 or m % 3 == 0: continue
    count += 1
    run = 0; x = m
    while x % 2 == 1: x = S(x); run += 1              # length of the initial run of odd inputs
    r = run - 1; z = m                                # z = S^r(m) is the last odd input of that run
    for _ in range(r): z = S(z)
    if r == 0: ok = False; break
    if z % 36 not in (17, 29) or z < 54000 or (z + 1) % 3 ** r != 0: ok = False; break
    n = first_date(z)
    x = m; dropped = False
    for _ in range(r + n):
        x = S(x)
        if x < m: dropped = True; break
    ok &= dropped; worst_r = max(worst_r, r)
print(f'eligible m below one million: {count}; all reach the two classes and drop by the predicted date: {ok}; largest r: {worst_r}')

# 5. the delay family: constants for a = 16 and the exact date of the first score <= -2 for several a
def family(a):
    A = 2 ** a
    u = next(u for u in range(1, 27 * A) if (A * u) % 27 == 23 and (3 ** a * u) % A == 1) if a <= 16 else None
    if u is None:
        r = (23 * pow(A, -1, 27)) % 27; s = pow(3 ** a, -1, A)
        u = next(r + 27 * t for t in range(A) if ((r + 27 * t) - s) % A == 0) if a <= 20 else (r + 27 * (((s - r) * pow(27, -1, A)) % A))
    y = A * u - 1; z = (4 * y - 1) // 3; p = (8 * y - 5) // 9
    assert 0 < u < 27 * A and (A * u) % 27 == 23 and (3 ** a * u) % A == 1 and (4 * y - 1) % 3 == 0 and (8 * y - 5) % 9 == 0
    return p, z, y
p, z, y = family(16)
print('a=16: p, z, y =', p, z, y)
all_ok = True
for a in list(range(16, 41)) + [64, 128]:
    p, z, y = family(a)
    x = z; score = 0; first_neg2 = None; first_below_p = None
    for n in range(1, 4 * a + 20):
        score += 2 if x % 2 else -3; x = S(x)
        if first_below_p is None and x < p: first_below_p = n
        if first_neg2 is None and score <= -2: first_neg2 = n
    good = (S(p) == z and S(S(z)) == y and z % 36 == 29 and p < y < z and first_neg2 == a + 3 + (2 * a) // 3 and first_below_p is not None and first_below_p <= first_neg2)
    all_ok &= good
    if a in (16, 17, 21, 32): print(f'a={a}: first score <= -2 at date {first_neg2} (formula {a + 3 + (2 * a) // 3}), first value below p at date {first_below_p}')
print('delay family, a = 16..40, 64, 128: date formula and drop below p hold:', all_ok)
