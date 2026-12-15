#!/usr/bin/env python3
"""(a) Exact arithmetic of W248's opening example for both signs; (b) N326 vacuity; (c) reality scan of
both maps: how many b-step stretches above Y with returns below 6Y real small orbits achieve."""
import math, sys
from fractions import Fraction as F

# (a) x1 > Y forces x0 odd and x0 > (2Y-1)/3 (3x+1) or > (2Y+1)/3 (3x-1); then 6Y vs B*x0
worst = {1: F(0), -1: F(0)}
for sg in (1, -1):
    for Y in range(2, 200001):
        # least odd x0 <= Y with (3x0+sg)/2 > Y
        x0 = (2 * Y - sg) // 3 + 1
        while x0 % 2 == 0 or (3 * x0 + sg) // 2 <= Y: x0 += 1
        if x0 > Y: continue
        assert F(x0) > F(2 * Y - sg, 3)
        worst[sg] = max(worst[sg], F(6 * Y, x0))
print("(a) sup 6Y/x0 over Y<=2e5 with x1>Y: 3x+1 %.6f (W248 uses B=10), 3x-1 %.6f" % (float(worst[1]), float(worst[-1])))
print("    least Y where x0<3 is possible: none matter; for Y>=5 every admissible x0>=3 so 6Y<9x0+3<=10x0")
for Y in (2**20, 2**40, 2**60):
    b = Y.bit_length() - 1
    print("    Y=2^%d: b=%d, log2 x0 < b+1 = %d; two omitted stretches cost 2b = %d; margin b-1 = %d must beat o(n), n=20b=%d" % (b, b, b + 1, 2 * b, b - 1, 20 * b))

# (b) N326: Y >= 4096*2^n and x0 in [0.8Y, 0.8005Y]  =>  log2 x0 - n >= 12 + log2 0.8
print("(b) N326 regime: log2 x0 - n >= %.4f > 0, so W248 (1) holds with J empty and zero error; every later date has x_a > Y, so every sub-interval is vacuous too" % (12 + math.log2(0.8)))
print("    N326 number of free choices at length n: floor((n-1)/520), e.g. n=2^20 -> %d; W248 needs a FIXED number m of pieces" % ((2**20 - 1) // 520))

# (c) reality scan
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 20
for sg in (1, -1):
    best_ratio = (0, None); best_k = (0, None); hist = {}
    for x0 in range(5, LIM):
        Y = x0; b = Y.bit_length() - 1
        x = x0; t = 0; k = 0; ok_ret = True
        while True:
            x = (3 * x + sg) >> 1 if x & 1 else x >> 1
            t += 1
            if x <= Y: break
            if t % b == 0:
                if ok_ret and x < 6 * Y: k += 1
                else: ok_ret = False
            if t > 100000: break
        r = t - 1
        if r / b > best_ratio[0]: best_ratio = (r / b, x0)
        if k > best_k[0]: best_k = (k, x0)
        hist[k] = hist.get(k, 0) + 1
    print("(c) %s, Y=x0<%d: max steps above Y per bit %.2f at x0=%d; max consecutive b-stretches above Y with every checkpoint <6Y: %d at x0=%d; counts by k: %s" % (
        "3x+1" if sg == 1 else "3x-1", LIM, best_ratio[0], best_ratio[1], best_k[0], best_k[1], dict(sorted(hist.items()))))
