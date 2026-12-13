#!/usr/bin/env python3
"""Monte Carlo continuation of sync.c to large h (reviewer B).
Random n of 1200 bits (so 3^h*h << n for h <= 400 and the merge test is the residue test).
Reports the fraction of pairs (n, n+1) not yet synchronized (same shortcut value, same odd count) at step h.
Usage: sync_mc.py samples H seed"""
import random, sys, math
samples, H, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
first = []
for _ in range(samples):
    n = rng.getrandbits(1200) | (1 << 1199)
    x, y, kx, ky, t = n, n + 1, 0, 0, None
    for j in range(1, H + 1):
        if x & 1: x = (3 * x + 1) >> 1; kx += 1
        else: x >>= 1
        if y & 1: y = (3 * y + 1) >> 1; ky += 1
        else: y >>= 1
        if x == y:
            assert kx == ky
            t = j; break
    first.append(t)
for h in (24, 50, 100, 200, 300, 400):
    if h > H: break
    bad = sum(1 for t in first if t is None or t > h) / samples
    print(f"h={h:3d} unsynchronized {bad:.4f}  x sqrt(h) = {bad*math.sqrt(h):.3f}")
