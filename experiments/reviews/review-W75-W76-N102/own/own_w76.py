"""Independent checks for W76 (and the W75 numbers it feeds), written by the referee.
Everything is exact integer arithmetic. Sections:
 (a) the conversion restricted word -> general survivor, exhaustively, plus/minus sign
 (b) M_n by residue lifting (n <= 26), m_k by brute force, and the inequality for every n
 (c) the 2^k-1 obstruction
 (d) do general record holders fit the template, or any fixed-length positive-block family?
 (e) W75 arithmetic
"""
import math, sys
from fractions import Fraction

def step(x, s):            # s=+1: 3x+1 rule; s=-1: 3x-1 mirror (shortcut maps)
    return (3*x + s)//2 if x % 2 else x//2

def word(x, n, s=1):
    b = []
    for _ in range(n):
        b.append(x % 2); x = step(x, s)
    return b

def tau(x, cap, s=1):
    """first j with 3^a_j < 2^j (coefficient failure), None if passes cap"""
    a = 0
    for j in range(1, cap+1):
        if x % 2: a += 1
        x = step(x, s)
        if 3**a < 2**j: return j
    return None

TRI = {'A': [1,1,0], 'B': [1,0,1]}

# ---------- (a) restricted words, least starts and lifts ----------
def legal_words(n, sign):
    """all no-AA words of length n with the least residue u mod 8^n realising them.
    plus rule: u -> ceil(9u/8), A iff u%8==0, B iff u%8==7, x = 2u-5
    minus rule: u -> floor(9u/8), A iff u%8==0, B iff u%8==1, x = 2u+5"""
    out = []
    def letter(u):
        if u % 8 == 0: return 'A'
        if sign == 1 and u % 8 == 7: return 'B'
        if sign == -1 and u % 8 == 1: return 'B'
        return None
    def nxt(u): return -((-9*u)//8) if sign == 1 else (9*u)//8
    # lift: residue r mod 8^j realising j letters; try r + 8^j t
    level = [(0, '')]  # residue mod 8^0
    for j in range(n):
        new = []
        for r, w in level:
            for t in range(8):
                u = r + t*8**j
                v = u; ww = ''
                ok = True
                for _ in range(j+1):
                    L = letter(v)
                    if L is None or (L == 'A' and ww.endswith('A')): ok = False; break
                    ww += L; v = nxt(v)
                if ok: new.append((u, ww))
        level = new
    return level

def check_conversion(nmax, sign, lifts=3):
    cases = 0; worst = None
    for n in range(2, nmax+1):
        ws = legal_words(n, sign)
        assert len(ws) == fib(n+2), (n, len(ws))
        for r, w in ws:
            base = r if (r > 0 or sign == -1) else 8**n
            if sign == 1 and base < 7: base += 8**n   # u must give x>0
            for L in range(lifts):
                u = base + L*8**n
                x = 2*u - 5 if sign == 1 else 2*u + 5
                assert x > 0
                expect = sum((TRI[c] for c in w), [])
                assert word(x, 3*n, sign) == expect, (n, w, u)
                drop = 2 if w[0] == 'B' else 5
                assert w[0] == 'B' or w[:2] == 'AB'
                y = x
                for _ in range(drop): y = step(y, sign)
                if sign == 1:
                    assert y == ((3*x+1)//4 if drop == 2 else (27*x+23)//32)
                    assert 4*y == 3*x+1 if drop == 2 else 32*y == 27*x+23
                    assert 32*y <= 27*x+23
                else:
                    assert 4*y == 3*x-1 if drop == 2 else 32*y == 27*x-23
                rem = 3*n - drop
                bits = word(y, rem, sign)
                assert bits == expect[drop:]
                a = 0; mn = None
                for j, e in enumerate(bits, 1):
                    a += e
                    mult = Fraction(3**a, 2**j)
                    mn = mult if mn is None or mult < mn else mn
                assert mn >= Fraction(9, 8), (n, w, mn)
                worst = mn if worst is None or mn < worst else worst
                cases += 1
    return cases, worst

_fib = [0, 1]
def fib(k):
    while len(_fib) <= k: _fib.append(_fib[-1] + _fib[-2])
    return _fib[k]

print('(a) plus rule, n=2..16, least start + 2 lifts:', check_conversion(16, 1))
print('(a) minus rule (3x-1 mirror, x=2u+5, u->floor(9u/8)), n=2..14:', check_conversion(14, -1))

# ---------- (b) M_n and m_k ----------
def M(n, sign=1):
    best = None
    for r, w in legal_words(n, sign):
        u = r
        if sign == 1:
            while u < 7: u += 8**n
        else:
            if u == 0: u = 8**n      # least POSITIVE u
        best = u if best is None or u < best else best
    return best

Ms = {n: M(n) for n in range(1, 21)}
print('(b) M_n plus, n=1..20:', [Ms[n] for n in range(1, 21)])
Mminus = [M(n, -1) for n in range(1, 15)]
print('(b) M_n minus (mirror), n=1..14:', Mminus)

TAUCAP = 400
taus = {x: tau(x, TAUCAP) for x in range(1, 400000)}
def m(k):
    for x in range(1, 400000):
        t = taus[x]
        if t is None or t > k: return x
    raise ValueError(k)
rows = []
for n in range(2, 21):
    k = 3*n - 5
    bound = Fraction(27*Ms[n] - 56, 16)
    mk = m(k)
    assert mk <= bound
    rows.append((n, k, mk, Ms[n], float(math.log10(bound/mk))))
for r in rows: print('   n=%d k=%d m_k=%d M_n=%d log10(bound/m_k)=%.2f' % r)
# n >= 20 by monotonicity: m_k nondecreasing, M_n nondecreasing
m166 = m(166); m169 = m(169)
print('(b) m_166 =', m166, ' m_169 =', m169, ' tau(381727) =', taus[381727])
print('    for 20<=n<=57: m_{3n-5} <= m_166 =', m166, '< (27*M_20-56)/16 =', (27*Ms[20]-56)//16, ':', m166 < (27*Ms[20]-56)/16)
print('    mirror: m^-_k = 1 for all k tested:', all(tau(1, k, -1) is None for k in (10, 100, 1000)),
      '; start 7 word =', ''.join(map(str, word(7, 12, -1))), '; restart y =', (3*7-1)//4, 'tau^-(5) =', tau(5, 3000, -1))

# ---------- (c) 2^k - 1 ----------
ok = True
for k in range(4, 61):
    x = 2**k - 1
    v = x
    for j in range(1, k+1):
        v = step(v, 1)
        ok &= (v == 3**j * 2**(k-j) - 1)
    w = word(x, k+1)
    ok &= w[:k] == [1]*k and w[1:4] == [1, 1, 1]
    t = tau(x, 5000)
    ok &= (t is not None and t > k)
print('(c) 2^k-1 opens with k odd steps, passes >= k steps, letters 2-4 are 111 (k=4..60):', ok)

# ---------- (d) records vs templates ----------
records = [1, 3, 7, 27, 703, 10087, 35655, 270271, 362343, 381727, 626331, 1027431, 1126015, 8088063,
           13421671, 20638335, 26716671, 56924955, 63728127, 217740015, 1200991791]
def template_ok(bits):
    """bits = '1' followed by A/B triples (last one may be partial), no AA"""
    if not bits or bits[0] != 1: return False
    prev = None; i = 1
    while i < len(bits):
        chunk = bits[i:i+3]
        if chunk == [1, 1, 0][:len(chunk)] and len(chunk) == 3: c = 'A'
        elif chunk == [1, 0, 1][:len(chunk)] and len(chunk) == 3: c = 'B'
        elif len(chunk) < 3 and (chunk == [1, 1, 0][:len(chunk)] or chunk == [1, 0, 1][:len(chunk)]): c = None
        else: return False
        if c == 'A' and prev == 'A': return False
        if c is None and prev == 'A' and chunk == [1, 1]: return False
        prev = c; i += 3
    return True
def longest_template(bits):
    best = 0
    for s in range(len(bits)):
        lo, hi = 0, len(bits) - s
        # template_ok is prefix-closed, so binary search the longest ok length from s
        while lo < hi:
            mid = (lo + hi + 1)//2
            if template_ok(bits[s:s+mid]): lo = mid
            else: hi = mid - 1
        best = max(best, lo)
    return best
def min_block(bits, maxshift=5):
    """least L such that for some restart s<=maxshift every complete length-L block of
    bits[s:] has 3^a > 2^L (a variable-odd-count block family), with >= 2 blocks"""
    n = len(bits)
    pre = [0]
    for e in bits: pre.append(pre[-1] + e)
    for L in range(1, n):
        for s in range(0, maxshift+1):
            nb = (n - s)//L
            if nb < 2: continue
            if all(3**(pre[s+(i+1)*L] - pre[s+i*L]) > 2**L for i in range(nb)): return L, s
    return None, None
print('(d) record, tau, longest template run (any start), template from restart s<=5?, least positive-block length L (restart<=5), count of 00 in window')
for r in records:
    t = tau(r, 2000)
    bits = word(r, t - 1)                          # the passing window
    lt = longest_template(bits)
    tr = any(template_ok(bits[s:]) for s in range(0, 6))
    L, s = min_block(bits)
    z = sum(1 for i in range(len(bits)-1) if bits[i] == 0 == bits[i+1])
    print('   %11d tau=%3d longest_template=%3d restart_fit=%s minL=%s (s=%s) 00s=%d' % (r, t, lt, tr, L, s, z))

# ---------- (e) W75 arithmetic ----------
phi = (1 + 5**0.5)/2
print('(e) 84/2075 = %.4f%%, 25529/2075 = %.3f, 2159-2075 = %d' % (100*84/2075, 25529/2075, 2159-2075))
print('    log(phi)/log(8/phi) = %.4f ; F(40)-1 = %d' % (math.log(phi)/math.log(8/phi), fib(40)-1))
