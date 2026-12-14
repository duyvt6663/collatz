# Independent random control for W62/W63: a fresh ABUB tail (own seed), residues by
# digit lifting, carries from stored orbit values; compare per-T success frequencies
# with the W63 limits 9^-T/8 (sum 1/64) and check the overlap rule on every success.
import sys, random
from collections import Counter
sys.set_int_max_str_digits(0)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 24000
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 777)
e = []
for _ in range(N // 4): e += [1, 0, rng.randrange(2), 0]
# digit lifting
R, V, P, h = 0, 0, 1, []
for n, b in enumerate(e):
    k = (b - V) % 8; h.append(k); R += k << (3 * n); V += k * P
    V = (9 * V - b) // 8; P *= 9
TMAX = 40
W = [R]
for i in range(TMAX + 1):
    assert W[-1] % 8 == e[i]; W.append((9 * W[-1] - e[i]) // 8)
print('octal digit counts', sorted(Counter(h).items()))
pairs = Counter(zip(h, h[1:])); print('octal pair counts min/max', min(pairs.values()), max(pairs.values()), 'expected', (N - 1) / 64)
byT = Counter(); J = []; widths = 0; censored = 0; viol = 0
for d in range(1, N - TMAX - 1):
    mask = (1 << (3 * d)) - 1; widths += 1
    r0 = W[0] & mask
    for i in range(TMAX):
        r1 = W[i + 1] & mask
        c, rem = divmod(8 * r1 - 9 * r0 + e[i], 1 << (3 * d)); assert rem == 0
        if c: break
        r0 = r1
    else:
        censored += 1; continue
    J.append((d, i))
    if c == -8:
        T = i + 1; byT[T] += 1
        z = R & ((1 << (3 * (d + T))) - 1)
        if not z < 1 << (3 * d): viol += 1
print('widths', widths, 'censored(J>=%d)' % TMAX, censored, 'max J', max(j for _, j in J))
tot = sum(byT.values())
print('successes', tot, 'fraction %.5f' % (tot / widths), 'limit 1/64 = %.5f' % (1 / 64))
for T in sorted(byT): print('  T=%d count %d frac %.5f limit %.5f' % (T, byT[T], byT[T] / widths, 9.0**-T / 8))
print('overlap-rule violations (success but R_{d+T} >= 8^d):', viol)
