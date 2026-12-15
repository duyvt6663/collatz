#!/usr/bin/env python3
"""Checks of the cycle-reduction steps shared by W139 sec. 5 and W140 sec. 7.

(a) Batch lemma (8): a batch of r odd runs plus following even runs, started at an odd x,
    has length L <= 2^{r+2} h and end height h' <= h + L, where h = log2(x+1).
    Exhaustive over odd x < 2^20, r = 1..4; also reports the worst ratio L/h.
(b) Record charging: along real orbits cut into r-run batches, the record of boundary heights
    obeys  log rec <= log h0 + (#batches with L <= 2h) log 3 + (#bands hit + 1) log(2^{r+3} G)
    for any G >= 2, with bands = greedy G-adic cover of the exceptional lengths that occur.
    Run with small G (2, 4, 16) so that the band term is actually exercised.
"""
import math, random

def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def batch(x, r):
    """from odd x, run r odd runs and their following even runs; return (L, end value)"""
    L = 0; runs = 0
    while runs < r:
        while x % 2 == 1:
            x = T(x); L += 1
        runs += 1
        while x % 2 == 0:
            x = T(x); L += 1
            if x == 1:  # reached 1: the even run is over (1 is odd)
                break
    return L, x

def part_a():
    worst = {}
    for r in range(1, 5):
        wr = 0.0; viol = 0
        for x in range(3, 1 << 20, 2):
            h = math.log2(x + 1)
            L, y = batch(x, r)
            h2 = math.log2(y + 1)
            if not (L <= (1 << (r + 2)) * h + 1e-9 and h2 <= h + L + 1e-9):
                viol += 1
            wr = max(wr, L / h)
        worst[r] = (wr, viol)
    return worst

def part_b(seed=1):
    rng = random.Random(seed)
    results = []
    for r in (1, 2):
        for G in (2, 4, 16):
            maxslack = -1e9; trials = 0
            for t in range(300):
                bits = rng.randint(20, 400)
                x = rng.getrandbits(bits) | 1
                # also some all-ones starts, which make long first runs
                if t % 5 == 0:
                    x = (1 << bits) - 1
                h0 = math.log2(x + 1); rec = h0
                normal = 0; exc_lengths = []
                cur = x
                for _ in range(400):
                    if cur == 1:
                        break
                    h = math.log2(cur + 1)
                    L, nxt = batch(cur, r)
                    if L <= 2 * h:
                        normal += 1
                    else:
                        exc_lengths.append(L)
                    cur = nxt
                    # advance to the next odd value (batches start at odd run starts)
                    rec = max(rec, math.log2(cur + 1))
                # greedy band cover of exceptional lengths >= G, plus the short band [1, G)
                ex = sorted(set(l for l in exc_lengths if l >= G))
                bands = 0; i = 0
                while i < len(ex):
                    U = ex[i]; bands += 1
                    while i < len(ex) and ex[i] < G * U:
                        i += 1
                bound = math.log(h0) + normal * math.log(3) + (bands + 1) * math.log(2 ** (r + 3) * G)
                maxslack = max(maxslack, math.log(rec) - bound)
                trials += 1
            results.append((r, G, trials, maxslack))
    return results

if __name__ == "__main__":
    wa = part_a()
    for r, (wr, viol) in wa.items():
        print(f"(a) r={r}: odd x < 2^20, worst L/h = {wr:.3f} (claimed cap 2^(r+2) = {2**(r+2)}; geometric cap 3(2^r-1) = {3*(2**r-1)}), violations = {viol}")
    for r, G, n, s in part_b():
        print(f"(b) r={r} G={G}: {n} orbits, max(log record - charging bound) = {s:.3f} (must be <= 0)")
