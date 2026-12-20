# Size the explicit constants inside the package's Rhin proof, and test lcm(1..n) <= 3^n below its threshold.
import math, sys, time
from fractions import Fraction
def scale_factor_log2(log2K):
    # scaleFactor = max(D*G^start, D*G*(2E)^exponent) with D = 1296*K*12^14, E = 2592000*K*12^14, G = 72^2, start 8, exponent 13
    l12 = 14*math.log2(12)
    D = math.log2(1296) + log2K + l12
    E = math.log2(2592000) + log2K + l12
    G = 2*math.log2(72)
    return max(D + 8*G, D + G + 13*(1 + E)), D + 8*G, D + G + 13*(1 + E)
for name, log2K in [('K = 1', 0.0)]:
    s, a, b = scale_factor_log2(log2K)
    print(f'{name}: log2(scaleFactor) = {s:.1f} (terms {a:.1f}, {b:.1f}); final factor 1/(2*scaleFactor) = 10^{-(s+1)*math.log10(2):.1f}')
# exact value for K = 1
D = 1296*12**14; E = 2592000*12**14; G = 72**2
S = max(D*G**8, D*G*(2*E)**13)
print('K = 1: scaleFactor =', f'{S:.4e}', '-> bound |L| >= %.3e * H^-13.3 for H >= 2' % (1/(2*S)))
# the package's own K = 1 + sum_{i<993300} lcm(1..i): size via psi; and lcm(1..n) <= 3^n test at every n where the lcm changes
N = 993300
sieve = bytearray([1])*(N+1); sieve[0:2] = b'\x00\x00'
for i in range(2, int(N**0.5)+1):
    if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
events = []
for p in range(2, N):
    if sieve[p]:
        q = p
        while q < N:
            events.append((q, p)); q *= p
events.sort()
t = time.time(); L = 1; P = 1; last = 0; worst = (0, 0.0); bad = []; log3 = math.log(3)
lnL = 0.0
for n, p in events:
    L *= p; lnL += math.log(p)
    P *= 3**(n-last); last = n
    if L > P: bad.append(n)
    r = lnL/(n*log3)
    if n >= 100 and r > worst[1]: worst = (n, r)
print(f'lcm(1..n) <= 3^n checked exactly at all {len(events)} prime powers below {N} (so for every n < {N}): violations = {bad[:5]}, {time.time()-t:.0f}s')
print(f'largest ratio log(lcm)/log(3^n) for n >= 100: {worst[1]:.5f} at n = {worst[0]}')
log2K_pkg = lnL/math.log(2)      # log2 of lcm(1..N-1), the largest term of the package's K
s, a, b = scale_factor_log2(log2K_pkg)
print(f"package's own K ~ lcm(1..{N-1}): about 10^{lnL/math.log(10):.0f}; then log2(1/factor) ~ {s+1:.3e} bits")
# what the constant costs in Steiner's one-cycle argument: 2^-k > c*(1.585k)^-13.3  =>  k < log2(1/c) + 13.3*log2(1.585k)
for name, bits in [("Rhin's printed bound (factor 1)", 0.0), ('this proof with K = 1', scale_factor_log2(0.0)[0]+1), ("this proof with the package's K", s+1)]:
    k = 10.0
    for _ in range(100): k = bits + 13.3*math.log2(1.585*k) + 1
    print(f'one-cycle argument, {name}: odd steps k at most about {k:,.0f}')
