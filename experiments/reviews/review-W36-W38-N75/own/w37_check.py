"""Independent checks of W37 (own code).
1. M_t(k) by my own DP over (time, odd count) with exact integer comparisons,
   compared with the author's band_bound.prefixes for k=29, t<=1024, and by explicit
   word enumeration for small k.
2. Asymptotics: M_t(29) * t^1.5 / 2^(D t) for large t.
3. S_k: brute force over all k-step words for k<=16 vs gate.cap.
4. The band bound against the actual record-contributor counts per band from my census.
5. The two necessary inequalities checked on actual paths (k<=16): for every recorded
   input u and every threshold where it is recorded, pick t as in W37 and test.
"""
import sys, math, itertools, re
sys.path.insert(0, sys.argv[1])
from band_bound import prefixes, limits
from gate import cap

def myM(k, tmax):
    # word read backward; a = ones in first s positions. tests: 4*3^k*3^a > 3*2^k*2^s for all s
    # and 2*3^a > 2^s at the end.
    rows = {0: 1}; out = [1]
    for s in range(1, tmax+1):
        new = {}
        for a, n in rows.items():
            for b in (0, 1):
                a2 = a + b
                if 4 * 3**k * 3**a2 > 3 * 2**k * 2**s:
                    new[a2] = new.get(a2, 0) + n
        rows = new
        out.append(sum(n for a, n in rows.items() if 2 * 3**a > 2**s))
    return out

def brute_M(k, tmax):
    res = [1]
    for t in range(1, tmax+1):
        n = 0
        for w in itertools.product((0, 1), repeat=t):
            a = 0; ok = True
            for s, b in enumerate(w, 1):
                a += b
                if not (3**a / 2**s > 0.75 * (2/3)**k * (1 + 1e-15)) and not (4*3**k*3**a > 3*2**k*2**s):
                    ok = False; break
            if ok and 2*3**a > 2**t: n += 1
        res.append(n)
    return res

def S_brute(k):
    B = 1 << k; n = 0
    for w in itertools.product((0, 1), repeat=k):
        a = 0; ok = True
        for j, b in enumerate(w, 1):
            a += b
            if not (3**a * 3*B > 2**j * (3*B - k)): ok = False; break
        n += ok
    return n

def step(v): return (3*v+1)//2 if v & 1 else v//2

def main():
    k = 29
    A = prefixes(k, 1024); M = myM(k, 1024)
    print('M_t(29) own DP == author prefixes for t<=1024:', A == M)
    for kk in range(2, 8):
        assert myM(kk, 12) == brute_M(kk, 12) == prefixes(kk, 12)[:13]
    print('M_t(k) explicit words == DP for k=2..7, t<=12: True')
    D = -(math.log2(3)**-1)*math.log2(math.log(2)/math.log(3)) - (1-1/math.log2(3))*math.log2(1-math.log(2)/math.log(3))
    p = math.log(2)/math.log(3); D = -p*math.log2(p) - (1-p)*math.log2(1-p)
    print('D =', round(D, 6))
    for t in (64, 128, 256, 512, 768, 1024):
        print(' t', t, 'M_t*t^1.5/2^(Dt) =', '%.4g' % (M[t] * t**1.5 / 2**(D*t)), ' M_t/2^t =', '%.3g' % (M[t] / 2**t))
    for kk in range(2, 17):
        assert S_brute(kk) == cap(kk), kk
    print('S_k brute force == gate.cap for k=2..16: True; cap(29) =', cap(29))
    # bound vs actual band counts
    bands = {}
    for f in sys.argv[2:]:
        for line in open(f):
            if line.startswith('BAND '):
                parts = line.split(); kk = int(parts[1])
                bands[kk] = {int(a): int(b) for a, b in (x.split(':') for x in parts[2:])}
    worst = (0, None)
    for kk, row in sorted(bands.items()):
        if kk < 2: continue
        L = limits(kk, max(row) + 1 if row else 1)
        for j, n in row.items():
            assert n <= L[j], (kk, j, n, L[j])
            r = n / L[j]
            if r > worst[0]: worst = (r, (kk, j, n, L[j]))
    print('band bound holds for every band, k=2..29; largest actual/bound =', '%.4f' % worst[0], worst[1])
    for j in (19, 20, 21, 22, 23):
        print('  k=29 band', j, 'actual', bands[29].get(j, 0), 'bound', limits(29, 24)[j], 'ratio to 2^j S_k', limits(29,24)[j] / (cap(29) << j))
    # necessary inequalities on actual paths
    checked = 0
    for kk in range(4, 17):
        B = 1 << kk
        for x in range(B//2, B):
            pth = [x]; y = x
            while True:
                y = step(y)
                if y <= B: break
                pth.append(y)
            n = len(pth) - 1
            if n < kk: continue
            m = [None] + [min(pth[i:i+kk]) for i in range(1, n-kk+2)]
            best = m[1]
            for i in range(2, len(m)):
                if m[i] > best:
                    u = pth[i-1]; zlo = best; best = m[i]
                    for z in (zlo, m[i]-1):
                        j = u.bit_length() - 1 - kk
                        idx = i - 1                 # position of u
                        assert idx >= j + 1        # at least j steps (plus the start) before u
                        if j < kk: t = 0
                        else:
                            ts = [s for s in range(j-kk+1, j+1) if pth[idx-s] <= z]
                            assert ts; t = ts[0]
                        a = 0
                        for s in range(1, t+1):
                            a += pth[idx-s] & 1
                            assert 4*3**kk*3**a > 3*2**kk*2**s
                        assert 2*3**a > 2**t
                        checked += 1
    print('W37 necessary inequalities hold on', checked, 'actual (u, z) cases, k=4..16')

main()
