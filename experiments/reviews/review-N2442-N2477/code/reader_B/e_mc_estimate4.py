"""Audit N2477 estimate (4): Monte Carlo (seeded) estimate of E[|S_a| + log2(T^a x)] for larger widths,
to see the sqrt(b) scale.  Not exact: a sanity check of the size claimed, nothing more."""
import math, random
random.seed(24770004)
alpha = math.log2(3); d = 1 - alpha / 2
def lg2(n):
    s = n.bit_length() - 53
    return math.log2(n) if s <= 0 else math.log2(n >> s) + s
print("    b       a  samples   E|S_a|   Elog2(T^a x)    sum   s.e.   sum/sqrt(b)  sum/sqrt(b ln(b+1))   max sample/b   frac not yet at 1 by date a")
for b, M in ((32, 4000), (64, 4000), (128, 3000), (256, 2000), (512, 1500), (1024, 800), (2048, 400), (4096, 200), (8192, 100)):
    a = math.floor(b / d)
    vals = []; sa = sl = 0.0; notyet = 0
    for _ in range(M):
        x = random.randrange(1, 1 << b)
        S = 0; seen1 = (x == 1)
        t = 0
        while t < a:
            if x == 1:                      # in the cycle: remaining steps alternate +1,-1
                S += (a - t) % 2
                x = 1 if (a - t) % 2 == 0 else 2
                seen1 = True
                break
            if x & 1:
                x = (3 * x + 1) >> 1; S += 1
            else:
                x >>= 1; S -= 1
            t += 1
        if x == 1: seen1 = True
        notyet += (not seen1)
        v1 = abs(S); v2 = lg2(x)
        sa += v1; sl += v2; vals.append(v1 + v2)
    m = sum(vals) / M
    se = math.sqrt(sum((v - m) ** 2 for v in vals) / (M - 1) / M)
    print(f"{b:5d} {a:7d} {M:7d}  {sa/M:8.3f}  {sl/M:10.3f}  {m:8.3f} {se:6.3f}  {m/math.sqrt(b):9.4f}  {m/math.sqrt(b*math.log(b+1)):12.4f}   {max(vals)/b:12.4f}   {notyet/M:10.3f}")
