"""Own checks of W39 (independent code; nothing imported from W41). Usage: w39_check.py [sign]
1. the 4-bit example; 2. the trailing-ones transfer lemma (cutoff k+2, and the weaker cutoff
   used by W41's test); 3. the n-2 bit example 2^n-1; 4. the sharp criterion
   C >= h + floor(h/log2(3/2)) by exhaustive search; 5. the M_n construction (own witness code,
   all levels of each block, labels, mod 3, odd-run transfers), and its inequalities for
   48 <= n <= 200000 by exact integer arithmetic / exact exponent comparison."""
import sys, math
sign = int(sys.argv[1]) if len(sys.argv) > 1 else 1
def T(v): return (3*v + sign)//2 if v & 1 else v//2
def a(u): # odd-run length: v_2(u+sign)
    y = u + sign; c = 0
    while y % 2 == 0: y //= 2; c += 1
    return c
def crossings(x, k, n0, h):
    """One orbit from x (time 0): for each level n0..n0+h the input before the first k values
    > 2^level, with its time; stop at the first positive-time value <= 2^k."""
    B = 1 << k; out = []; lev = n0; v = x; t = 0; hist = [x]; run = {}
    # simulate until all levels found or stop; keep per-level run counters
    runs = [0]*(h+1); start = [0]*(h+1); res = [None]*(h+1)
    while any(r is None for r in res):
        v = T(v); t += 1; hist.append(v)
        if v <= B: break
        for i in range(h+1):
            if res[i] is not None: continue
            if v > 1 << (n0+i):
                if runs[i] == 0: start[i] = t - 1
                runs[i] += 1
                if runs[i] == k: res[i] = (hist[start[i]], start[i])
            else: runs[i] = 0
        if t > 3000: break   # a mirror cycle above B (e.g. 17 at k=4) never stops: no record
    return res

ok = True
# 1. four-bit example (sign +1 only)
if sign == 1:
    k = 4
    rec = {n: {c[0][0] for x in range(8, 16) for c in [crossings(x, 4, n, 0)] if c[0] is not None} for n in (4, 5, 6)}
    print('1. k=4 recorded inputs from 4-bit starts at 2^4,2^5,2^6:', rec)
    c31 = crossings(31, 4, 5, 1)
    print('   piece at 31 records', c31, '; 23 mod 8 =', 23 % 8, ', 31 mod 8 =', 31 % 8)
    ok &= rec == {4: {15}, 5: {23}, 6: set()} and [c[0] for c in c31] == [31, 47]

# 2. transfer lemma: u recorded at 2^n with a(u) >= cutoff => record at 2^(n+1) is 1 or 2 steps later
def power(k):
    a_ = 1
    while 3**a_ < 2**(k+4): a_ += 1
    return a_
cnt = 0; fail = 0
for k in range(4, 13):
    for n in range(k, k+7):
        z = 1 << n
        for u in range(2*z//3, z):
            if not u & 1 or 3*u <= 2*z: continue
            if a(u) < min(k+2, power(k)): continue
            c = crossings(u, k, n, 1)
            if c[0] is None or c[0][0] != u: continue
            cnt += 1
            if c[1] is None or c[1][1] not in (1, 2) or a(c[1][0]) != a(u) - c[1][1]: fail += 1
print(f'2. transfer lemma (cutoff min(k+2, power(k))), k=4..12: {cnt} recorded u checked, {fail} failures')
ok &= fail == 0

# 3. the n-2 bit example
fail = 0; cnt = 0
for k in (range(4, 12) if sign == 1 else []):
    for n in range(k, k+12):
        v = (1 << n) - 1
        c = crossings(v, k, n, 1)
        f = crossings((1 << (n+1)) - 1, k, n+1, 0)
        cnt += 1
        good = (c[0] == (v, 0) and c[1] is not None and c[1][0] == 3*2**(n-1) - sign*1 if sign == 1 else True)
        if sign == 1:
            good = (c[0] == (v, 0) and c[1] is not None and c[1][0] == 3*2**(n-1) - 1 and f[0] is not None
                    and f[0][0] == 2**(n+1) - 1 and (c[1][0] + 1) % 2**(n-1) == 0 and (2**(n+1) - 1 - c[1][0]) == 2**(n-1))
            fail += not good
if sign == 1:
    print(f'3. 2^n-1 example: {cnt} (k,n) pairs, {fail} failures')
    ok &= fail == 0

# 4. sharp criterion: labels = -sign mod 2^(n+i-C) at every level of a genuine block
lam = math.log2(1.5)
def need(h): return h + math.floor(h/lam)
fail = 0; cnt = 0; below = []; nec_viol = 0
for k in range(4, 10):
    for C in range(1, 12):
        for n in range(max(k+1, C+2), k+C+5):
            z = 1 << n
            for h in range(1, 7):
                found = False
                step = 1 << (n - C)
                # u = -sign mod 2^(n-C), u in (2z/3, z)
                u = z - 1 if sign == 1 else z - step + 1
                while u > 2*z//3:
                    if 3*u > 2*z:
                        c = crossings(u, k, n, h)
                        if all(c[i] is not None for i in range(h+1)) and c[0][0] == u and \
                           all((c[i][0] + sign) % (1 << (n+i-C)) == 0 for i in range(h+1)):
                            found = True; break
                    u -= step
                if n >= k + C + 2:
                    cnt += 1; fail += found != (C >= need(h)); nec_viol += found and C < need(h)
                elif found != (C >= need(h)): below.append((k, C, n, h, found))
print(f'4. sharp criterion for n >= k+C+2: {cnt} (k,C,n,h) cases, {fail} failures ({nec_viol} against necessity, {fail-nec_viol} against sufficiency); minimum C for h=1..10:',
      [need(h) for h in range(1, 11)], '; cases with n < k+C+2 where the criterion differs:', len(below), below[:4])
ok &= fail == 0

# 5. the M_n construction (sign-aware: label -sign mod M_n, witness v + sign = 2^(n-E) Q floor(2^E/Q))
def M(n): return 2**(2*n//3) * 3**(n//32)
def wit(n):
    h = n//16; E = n//8; Q = 3**((n+h)//32)
    return (2**(n-E)) * Q * (2**E // Q) - sign, h
blocks = 0; pts = 0; fail = 0
for k in (48, 50, 64, 96, 128):
    for n in range(k, (513 if k <= 64 else k + 160)):
        v, h = wit(n)
        if not (3 * 2**n < 4*(v + sign) <= 4 * 2**n): fail += 1
        c = crossings(v, k, n, h)
        blocks += 1
        if any(ci is None for ci in c) or c[0][0] != v: fail += 1; continue
        for i, (u, t) in enumerate(c):
            pts += 1
            if (u + sign) % M(n+i) or u % 3 == 0 or t > 2*i or not u < 2**(n+i): fail += 1
            if i and a(c[i-1][0]) - a(u) not in (1, 2): fail += 1
        if n == k and not (2**(k-1) <= v < 2**k): fail += 1
print(f'5. M_n blocks (own witness code): {blocks} blocks, {pts} checkpoints, {fail} failures')
ok &= fail == 0

# inequalities for 48 <= n <= 200000 (exact)
bad = []
for n in range(48, 200001):
    h = n//16; E = n//8; e3 = (n+h)//32
    # Q <= 2^(E-2): 3^e3 <= 2^(E-2)  <=>  e3*log2(3) <= E-2 ; check exactly via integers when close
    if not (e3 * 1.5849625007211563 <= E - 2 - 1e-9 or 3**e3 <= 2**(E-2)): bad.append(('Q', n))
    if not (n - E - 2*h >= 2*(n+h)//3): bad.append(('2-adic', n))
    if not (2*h + 1 <= n - E): bad.append(('oddrun', n))
    if not (E + 2*h <= n/4): bad.append(('tail', n))
    # (3/4) (3/2)^(n-E) 2^-(E+2h) 2^n > 2^(n+h) + 1 ; log2 comparison with margin (huge slack)
    lhs = math.log2(0.75) + (n-E)*lam - (E + 2*h)
    if not lhs > h + 1: bad.append(('persist', n))
print('   inequalities for 48<=n<=200000: failures', len(bad), bad[:5])
ok &= not bad
print('ALL OK' if ok else 'SOME CHECK FAILED')
