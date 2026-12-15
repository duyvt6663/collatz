"""Independent exact checks of the algebra in W178 sec. 2-5 and N254 recurrence (1)."""
import math, random
from fractions import Fraction as Fr
from tie_switch import word, lift, orbit, feasible
from decimal import Decimal

def T(y, s=1): return (3*y + s)//2 if y & 1 else y//2

# 1. period maps: Y -> lam*Y + C_b, with C_01 - C_10 = lam/3, C_10 >= lam/3 (3x+1);
#    for 3x-1 the difference is -lam/3 (the jump reverses).
print('1. period affine maps over one tie period')
for (p, d) in [(2,3),(3,4),(4,5),(5,7),(7,11),(8,11),(12,19),(53,84)]:
    lam = Fr(3**p, 2**d)
    for s in (1, -1):
        maps = {}
        for ch in (0, 1):
            bits = word(p, d, [ch, ch])        # ties at d, 2d
            seg = bits[d-1:2*d-1]              # from y_{d-1} (state before the pair) to y_{2d-1}
            a, c = Fr(1), Fr(0)
            for b in seg:
                a, c = (3*a/2, (3*c + s)/2) if b else (a/2, c/2)
            maps[ch] = (a, c)
        (a0, c0), (a1, c1) = maps[0], maps[1]   # ch=0: pair 01, ch=1: pair 10
        assert a0 == a1 == lam
        diff = c0 - c1
        print('  %s p/d=%d/%d  lam=%.5f  C01-C10 = %s*lam/3   C10/(lam/3) = %.4f   C01=%s C10=%s' % (
            '3x+1' if s == 1 else '3x-1', p, d, float(lam), diff/(lam/3), float(c1/(lam/3)),
            'pair 01 first two maps (3Y+2)/4' if s == 1 else '(3Y-2)/4', '(3Y+1)/4' if s == 1 else '(3Y-1)/4'))

# 2. recurrence (1) of N254 and the side conditions on feasible real paths
print('2. N254 recurrence (1) on feasible real paths (rational rho chosen inside the feasible interval)')
def rho_interval(y, c):
    N = len(y); L, U = -1e300, 1e300
    for a in range(N):
        for b in range(N):
            if a == b: continue
            v = math.log(y[a] - float(c)) - math.log(3*y[b])
            if b < a: L = max(L, v/(a-b))
            else: U = min(U, -v/(b-a))
    return max(L, 0.0), U
checked = viol = 0
rng = random.Random(7)
for (p, d, n) in [(2,3,9),(3,4,8),(4,5,7),(7,11,5)]:
    lam = Fr(3**p, 2**d); w = lam/3
    for c in (Fr(1,2), Fr(3,4), Fr(1), Fr(2), Fr(4)):
        for code in range(1 << n):
            ch = [(code >> i) & 1 for i in range(n)]
            bits = word(p, d, ch); x0 = lift(bits, 1); N = len(bits)
            for t in (0, 1, rng.randrange(1 << 40, 1 << 41)):
                x = x0 + t*(1 << N)
                if x == 0: continue
                y = orbit(x, bits, 1)
                if not feasible(y, c, True): continue
                lo, hi = rho_interval(y, c)
                if not hi - lo > 1e-12: continue
                rho = Fr(math.exp((lo + hi)/2)).limit_denominator(10**12)
                A = min(Fr(v) / rho**j for j, v in enumerate(y))
                if not all(A*rho**j <= v <= 3*A*rho**j + c for j, v in enumerate(y)): continue
                R = rho**d
                Cmap = None
                zs = []
                for m in range(1, n+1):
                    i = m*d; Y = y[i-1]; B = A*rho**i; bb = 1 - ch[m-1]   # N254: b=1 for '01'
                    z = (Y - 2*B)/w; F = 2*B*(R - lam)/w; beta = (2*c - 1)/lam
                    if bb == 1: ok = z >= 0
                    else: ok = z <= beta
                    zs.append((z, bb, F))
                    viol += not ok
                # recurrence z+ = lam z + b - f, f = F - C, with C = C0/w taken from the period map
                for (z, bb, F), (z2, _, F2) in zip(zs, zs[1:]):
                    a0, c0 = Fr(1), Fr(0)
                    seg = word(p, d, [1, 1])[d-1:2*d-1]   # '10' period map gives C0 (b=0)
                    for b in seg: a0, c0 = (3*a0/2, (3*c0+1)/2) if b else (a0/2, c0/2)
                    Cc = c0/w
                    assert z2 == lam*z + bb - (F - Cc), 'recurrence (1) fails'
                    assert F2 == R*F
                    checked += 1
print('  recurrence steps checked exactly:', checked, ' side-condition violations:', viol)

# 3. W178 sec. 5 constants
print('3. elementary constants')
l = math.log2(1.5); worst_m = worst_e = 0
for B10 in range(0, 100001):
    B = B10/1000
    k = math.floor((B + l)/(1 - l))            # largest k with k <= B + (k+1) l
    m = 2*k + 2                                # largest m with floor((m-1)/2) = k
    worst_m = max(worst_m, m - (6*B + 10))
    worst_e = max(worst_e, B + (6*B + 10)*l - (5*B + 6))
print('  max over B in [0,100] of m_max - (6B+10): %.3f (<=0 needed);  of endsize - (5B+6): %.3f' % (worst_m, worst_e))
B1 = lambda B: 5*B + 6 + 2*l
tot = lambda B: (6*B+10) + (6*B1(B)+10) + (6*B1(B1(B))+10) + 2
print('  three-run total for B=1000: %.1f  ->  coefficient %.3f (W178: 186)' % (tot(1000), (tot(2000)-tot(1000))/1000))

# 4. ceiling-difference words have at most k+1 factors of length k
print('4. mechanical words')
worst = 0
for _ in range(400):
    a = rng.random(); ph = rng.random(); n = 300
    S = [math.ceil(i*a + ph) for i in range(n+1)]
    wd = ''.join(str(S[i+1]-S[i]) for i in range(n))
    for k in range(1, 40):
        worst = max(worst, len({wd[i:i+k] for i in range(n-k+1)}) - (k+1))
print('  max of p(k)-(k+1) over 400 random lines, k<40:', worst)

# 5. sharpness example
ok = True
for H in range(2, 120):
    x = (1 << H) - 1; y = x
    for j in range(H+1):
        ok &= (2**j*(y+1) == 3**j*(x+1))
        ok &= (x*3**j <= y*2**j) and (2*y*2**j < (6*x*3**j + 2**j))
        y = T(y)
print('5. x=2^H-1: y_j=(3/2)^j(x+1)-1 and band [x(3/2)^j, 3x(3/2)^j+1/2) through j=H, H<120:', ok)
