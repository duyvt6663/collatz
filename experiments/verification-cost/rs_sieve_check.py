#!/usr/bin/env python3
"""Small-T sanity check of the 'recursive sufficiency' (rs) reduction in Barina's rs-worker
(github.com/xbarin02/collatz, src/rs-worker/rs-worker.c, added 2025-09-05, unpublished).

rs-worker tests only n = 4*3^T + 3 + 4*sum(a_i 3^i), a in {0,1}^T (2^T numbers) and then reports
"all numbers below 4*3^(T+1)+2 are now verified", given all n < 4*3^T+2 were verified before.

A minimal counterexample m in [4*3^T+2, 4*3^(T+1)+2) cannot drop below itself, and no smaller number
can share its trajectory (else that smaller number is a smaller counterexample, or lies below the old
limit). So the reduction is sound for a given T if every m in the range that is NOT one of the 2^T
tested numbers has a *structural* witness: m even or m = 1 mod 4 (drops in <= 2 steps), or some
p < m with T^a(p) = T^b(m) found by a backward search from m, T(m) or T^2(m) (the two odd steps that
every m = 3 mod 4 takes). The backward search never uses convergence, so a pass is a proof for that T.
For general T it is evidence only. Usage: python3 -I rs_sieve_check.py [Tmax]
"""
import sys

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def has_smaller_ancestor(v, bound, max_depth, cap):
    """Backward BFS over T-preimages of v (2v, and (2v-1)/3 when v = 2 mod 3); any node < bound?"""
    frontier, seen = [v], {v}
    for _ in range(max_depth):
        nxt = []
        for x in frontier:
            preds = [2 * x]
            if x % 3 == 2:
                preds.append((2 * x - 1) // 3)
            for p in preds:
                if p < bound:
                    return True
                if p <= cap and p not in seen:
                    seen.add(p)
                    nxt.append(p)
        frontier = nxt
        if not frontier:
            break
    return False

def tested_set(t):
    out = set()
    for a in range(1 << t):
        b = sum(3 ** i for i in range(t) if (a >> i) & 1)
        out.add(4 * 3 ** t + 3 + 4 * b)
    return out

def check(t):
    old, new = 4 * 3 ** t + 2, 4 * 3 ** (t + 1) + 2
    s = tested_set(t)
    unexplained, s_with_witness = [], 0
    for m in range(old, new):
        if m % 4 != 3:
            continue  # even: m/2 < m; m = 1 mod 4: T^2(m) = (3m+1)/4 < m
        w = any(has_smaller_ancestor(v, m, 6 * t + 12, 3 ** 4 * new)
                for v in (m, T(m), T(T(m))))
        if m in s:
            s_with_witness += w
        elif not w:
            unexplained.append(m)
    return old, new, len(s), s_with_witness, unexplained

if __name__ == "__main__":
    tmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for t in range(1, tmax + 1):
        old, new, ns, sw, un = check(t)
        print(f"T={t}: range [{old},{new}) size {new-old}, tested {ns} ({ns/(new-old):.4%}), "
              f"tested-with-witness {sw}, untested-without-witness {len(un)} {un[:5]}")
