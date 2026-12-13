#!/usr/bin/env python3
"""Parallel Monte Carlo of shift-one synchronization for large h (reviewer B).
Usage: sync_mc_par.py samples_per_proc procs H"""
import random, sys, math
from multiprocessing import Pool

def run(args):
    samples, H, seed = args
    rng = random.Random(seed); BITS = 2 * H + 200
    out = []
    for _ in range(samples):
        n = rng.getrandbits(BITS) | (1 << (BITS - 1))
        x, y, kx, ky, t = n, n + 1, 0, 0, None
        for j in range(1, H + 1):
            if x & 1: x = (3 * x + 1) >> 1; kx += 1
            else: x >>= 1
            if y & 1: y = (3 * y + 1) >> 1; ky += 1
            else: y >>= 1
            if x == y:
                t = j; break
        out.append(t)
    return out

if __name__ == "__main__":
    per, procs, H = map(int, sys.argv[1:4])
    with Pool(procs) as p:
        first = [t for part in p.map(run, [(per, H, 1000 + i) for i in range(procs)]) for t in part]
    N = len(first)
    for h in (100, 400, 1000, 2000, 4000, 7000, 10000):
        if h > H: break
        bad = sum(1 for t in first if t is None or t > h) / N
        sd = math.sqrt(bad * (1 - bad) / N)
        print(f"h={h:5d} unsynchronized {bad:.4f} (sd {sd:.4f})  x sqrt(h) = {bad*math.sqrt(h):.3f} +- {sd*math.sqrt(h):.3f}   x sqrt(h)/ln(h) = {bad*math.sqrt(h)/math.log(h):.3f}")
