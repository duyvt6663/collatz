"""Independent checks for the review of W52/W53/N89 (plain Python, exact integers)."""
import sys
sys.setrecursionlimit(10000)

def tau(x, cap=20000, p=3, s=1):
    """first j with p^A_j < 2^j for the map x -> x/2 (even), (p x + s)/2 (odd); None if censored"""
    num = 1
    for j in range(1, cap + 1):
        if x & 1:
            x = (p * x + s) >> 1; num *= p
        else:
            x >>= 1
        if num < (1 << j):
            return j
    return None

def walk(x, n, p=3, s=1):
    a = 0
    for _ in range(n):
        if x & 1:
            x = (p * x + s) >> 1; a += 1
        else:
            x >>= 1
    return x, a

def passes(x, n):
    t = tau(x, n + 1)
    return t is None or t > n

ok = True
def check(name, cond):
    global ok
    print(('PASS ' if cond else 'FAIL ') + name)
    ok = ok and cond

# 1. the 7/15 example and the length-18 example
check('7 reaches 20 in 5 steps, 15 in 6, both 4 odd', walk(7, 5) == (20, 4) and walk(15, 6) == (20, 4))
check('121471 reaches 246260 in 18 steps with 12 odd; 30367 in 16 with 12 odd',
      walk(121471, 18) == (246260, 12) and walk(30367, 16) == (246260, 12))
check('tau(121471)=20, tau(30367)=21', (tau(121471), tau(30367)) == (20, 21))

# 2. opening rule, all odd z < 2^21 (K = length of the opening odd run, u = first even value)
N = 1 << 21
cnt = {1: 0, 2: 0, 3: 0, '4+': 0}
for z in range(3, N, 2):
    q = z + 1; K = (q & -q).bit_length() - 1; q >>= K
    u = 3 ** K * q - 1
    assert walk(z, K)[0] == u and u % 2 == 0
    if K == 1:
        assert tau(z) == 2; cnt[1] += 1
    elif u % 4 == 0 and K == 2:
        assert tau(z) == 4; cnt[2] += 1
    elif u % 4 == 0:
        y = (z - 1) // 2
        assert walk(y, K + 1) == walk(z, K + 2) == (u // 4, K)
        assert passes(y, K + 1)
        if K == 3:
            assert tau(z) == 5 and passes(y, 4); cnt[3] += 1
        else:
            assert passes(z, K + 2); cnt['4+'] += 1
        assert tau(y) >= tau(z)
check('opening rule cases verified for all odd z < 2^21: %s' % cnt, True)

# 3. the 19 records: opening rule, residues mod 3 and 9
recs = [1, 3, 7, 27, 703, 10087, 35655, 270271, 362343, 381727, 626331, 1027431, 1126015, 8088063,
        13421671, 20638335, 26716671, 56924955, 63728127, 217740015]
def opening_ok(z):
    q = z + 1; K = (q & -q).bit_length() - 1; q >>= K
    return K >= 2 and (3 ** K * q - 1) % 4 == 2
check('every record above 3 obeys the opening rule', all(opening_ok(z) for z in recs if z > 3))
check('no record is 2 mod 3 or 4 mod 9 (predecessor sieve)', all(z % 3 != 2 and z % 9 != 4 for z in recs))
print('   records mod 8:', [z % 8 for z in recs])
print('   records mod 9:', [z % 9 for z in recs])

# 4. the 3-adic "through" witnesses: y = (2z-1)/3 for z = 5 mod 6; y = (8z-5)/9 for z = 4 mod 9 when y = 3 mod 8
bad = 0
for z in range(5, 1 << 18, 6):
    y = (2 * z - 1) // 3
    if not (walk(y, 1) == (z, 1) and (tau(y) or 10**9) >= (tau(z) or 10**9) + 1): bad += 1
check('z = 5 mod 6: y=(2z-1)/3 < z reaches z in one odd step, tau(y) >= tau(z)+1 (z < 2^18)', bad == 0)
bad = 0; n9 = 0
for z in range(13, 1 << 18, 18):          # z odd, z = 4 mod 9
    y = (8 * z - 5) // 9                   # y odd,odd,even -> z  (multiplier 9/8)
    if y % 8 != 3: continue
    n9 += 1
    if not (walk(y, 3) == (z, 2) and tau(y) >= tau(z) + 3): bad += 1
check('z = 13 mod 18 with (8z-5)/9 = 3 mod 8: y reaches z in 3 steps with multiplier 9/8, tau(y) >= tau(z)+3 (%d cases)' % n9, bad == 0)

# 5. the "other" equal-odd-count relations found by own/words_all.py and own/meet_scan.py
for (z, n, y, m) in [(2925287, 25, 365659, 22), (7963367, 25, 995419, 22), (768679, 30, 192167, 28)]:
    ez, az = walk(z, n); ey, ay = walk(y, m)
    print('   z=%d y=%d  T^%d(z)=%d (A=%d)  T^%d(y)=%d (A=%d)  z+1-2^d(y+1)=%d  tau(z)=%s tau(y)=%s  z mod 8=%d'
          % (z, y, n, ez, az, m, ey, ay, z + 1 - ((y + 1) << (n - m)), tau(z), tau(y), z % 8))
    check('  meeting with equal odd count, both pass arrival, z+1 != 2^d(y+1), tau(y)>=tau(z)',
          ez == ey and az == ay and passes(z, n) and passes(y, m) and z + 1 != ((y + 1) << (n - m)) and tau(y) >= tau(z))
z, y = 311295, 311291
check('same-length meeting (d=0): T^56(311295) == T^56(311291), same odd count, tau equal',
      walk(z, 56) == walk(y, 56) and walk(z, 55) != walk(y, 55) and tau(z) == tau(y) == 67)
print('   walk(311295,56)=%s walk(311291,56)=%s' % (walk(z, 56), walk(y, 56)))

# 5b. an unequal-odd-count meeting that removes a start 3 mod 8 that is 0 mod 3 (no predecessor)
z, y = 1275, 447
ez, az = walk(z, 4); ey, ay = walk(y, 12)
check('1275 (3 mod 8, 0 mod 3) and 447 meet at %d: z in 4 steps with 3 odd, y in 12 with 9 odd; rho=3^6/2^8>=1; tau(447)=%s >= tau(1275)=%s'
      % (ez, tau(y), tau(z)), ez == ey and (az, ay) == (3, 9) and passes(z, 4) and passes(y, 12) and tau(y) >= tau(z))

# 6. 703 group: starts after 77 steps, allowance 3, cost 6, fails at 81
v, a = walk(703, 77)
check('703 at step 77 is odd with 50 odd steps used; floor(51 log2 3)-77 = 3; v2(3v+1) = 6; tau = 81',
      v % 2 == 1 and a == 50 and (3 ** 51).bit_length() - 1 - 77 == 3 and ((3 * v + 1) & -(3 * v + 1)).bit_length() - 1 == 6 and tau(703) == 81)

# 7. 5x+1 plateau
check('5x+1: tau(1)=5, tau(3)=3, tau(5)=274, 7 passes 4096', tau(1, p=5) == 5 and tau(3, p=5) == 3 and tau(5, p=5) == 274 and tau(7, 4096, p=5) is None)

# 8. sign-blindness: the 3x-1 mirror
check('3x-1: 1 never fails (1 -> 1, multiplier (3/2)^n), so m_n = 1 for all n', tau(1, 5000, s=-1) is None)
check('3x-1: cycle starts 5 and 17 never fail (lap multipliers 9/8 and 3^7/2^11); 7 fails at step 2', all(tau(x, 5000, s=-1) is None for x in (5, 17)) and tau(7, s=-1) == 2)
# equal-odd-count meeting lemma on the mirror: all pairs y<z<2^13 meeting with same odd count, d>0
viol = 0; pairs = 0
cap = 400
def states(x, s):
    out = {}; a = 0; num = 1
    for j in range(1, cap + 1):
        if x & 1: x = (3 * x + s) >> 1; a += 1; num *= 3
        else: x >>= 1
        if num < (1 << j): break
        out.setdefault((x, a), j)
    return out
for s in (1, -1):
    seen = {}; pairs = 0; viol = 0
    for z in range(1, 1 << 13, 2):
        st = states(z, s)
        for key, n in st.items():
            if key in seen:
                y, m = seen[key]
                if m < n:
                    pairs += 1
                    ty = tau(y, cap, s=s) or cap + 1; tz = tau(z, cap, s=s) or cap + 1
                    if ty < tz: viol += 1
        for key, n in st.items():
            seen.setdefault(key, (z, n))
    check('3x%+d: equal-odd-count meeting lemma on all z < 2^13 (%d pairs, %d violations)' % (s, pairs, viol), viol == 0)
print('ALL PASS' if ok else 'SOME FAIL')
