"""Independent recomputation of M_n = least positive Z completing n legal rounds (8Z'=9Z+b, b in {0,1}),
n = 1..42, by meet in the middle; cross-checked by exhaustive digit lifting (n<=20) and direct search (n<=7).
Replays M_42 under the raw shortcut Collatz map from Y = 3Z-7."""
import bisect, json, sys, time

def mitm(n):
    D = 8**n; inv9 = pow(9, -1, D)
    c = [(8**i * pow(inv9, i+1, D)) % D for i in range(n)]
    h = n // 2
    def sums(idx):
        out = [(0, 0)]
        for i in idx:
            out = out + [((s + c[i]) % D, w | (1 << i)) for s, w in out]
        return out
    lo = [((-s) % D, w) for s, w in sums(range(h))]
    hi = sorted(((-s) % D, w) for s, w in sums(range(h, n)))
    hv = [s for s, _ in hi]
    best = None
    for a, wa in lo:
        j = bisect.bisect_left(hv, D - a)          # first B with a+B >= D: value a+B-D
        for k in (j, j+1):
            if k < len(hv):
                v = a + hv[k] - D
                if v > 0 and (best is None or v < best[0]): best = (v, wa | hi[k][1]); break
        k0 = 0 if a > 0 else bisect.bisect_right(hv, 0)   # first B with a+B > 0 (no wrap)
        if k0 < len(hv) and hv[k0] < D - a:
            v = a + hv[k0]
            if best is None or v < best[0]: best = (v, wa | hi[k0][1])
    v, w = best
    return v, ''.join(str((w >> i) & 1) for i in range(n))

def rounds(Z, cap=10**6):
    k = 0
    while k < cap and Z % 8 in (0, 7):
        Z = (9*Z + (Z % 8 == 7)) // 8; k += 1
    return k

t = time.time()
M = {}
for n in range(1, 43):
    v, w = mitm(n)
    zs = [v]
    for ch in w:
        b = int(ch); assert (9*zs[-1] + b) % 8 == 0; zs.append((9*zs[-1] + b)//8)
    assert rounds(v) >= n
    M[n] = (v, w)
print('MITM n=1..42 done in %.1f s' % (time.time() - t))

# exhaustive lifting tree, n <= 20 (2^20 leaves at depth 20)
lev = [(0, 0)]   # (least start mod 8^j, state after j rounds)
for j in range(20):
    nxt = []; d = 8**j; nine = 9**j
    for z, u in lev:
        for b in (0, 1):
            t_ = (-u - b) % 8
            z2, u2 = z + t_*d, u + t_*nine
            nxt.append((z2, (9*u2 + b)//8))
    lev = nxt
    mpos = min((z if z else 8**(j+1)) for z, _ in lev)
    assert mpos == M[j+1][0], (j+1, mpos, M[j+1][0])
print('exhaustive lifting agrees with MITM for n = 1..20')
# direct search n <= 7
best = {}
for Z in range(1, 8**7 + 1):
    k = min(rounds(Z, 8), 7)
    for n in range(1, k+1):
        if n not in best: best[n] = Z
assert all(best[n] == M[n][0] for n in range(1, 8)), best
print('direct search over Z <= 8^7 agrees for n = 1..7')

# raw Collatz replay of M_42 from Y = 3Z - 7
Z = M[42][0]; Y = 3*Z - 7; trip = []
def T(y): return (3*y + 1)//2 if y & 1 else y//2
for i in range(42):
    p = ''
    for _ in range(3):
        p += str(Y & 1); Y = T(Y)
    trip.append(p)
assert all(p in ('101', '011') for p in trip) and (Y + 7) % 3 == 0
Zf = (Y + 7)//3
print('M_42 =', Z, '; Y = 3Z-7 =', 3*Z-7, '; 42 raw triples all 101/011; Z_42 mod 8 =', Zf % 8, '; rounds(M_42) =', rounds(Z))
for n in (10, 20, 30, 40, 41, 42): print(n, M[n][0], M[n][0].bit_length())
print('M_41 < 2^84 <= M_42:', M[41][0] < 2**84 <= M[42][0])
print('nondecreasing:', all(M[n][0] <= M[n+1][0] for n in range(1, 42)))
json.dump({n: M[n] for n in M}, open('mn.json', 'w'))
