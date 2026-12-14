"""Referee: exact re-check of singleton finishes dumped by fast_dump (instrumented copy of fast.cpp).
For each reported x: x odd, B <= x < (hi0+1)*F; then iterate T exactly and find the first odd count m with
sum_{i<=m} B/u_i <= theta*m (exact Fractions), stopping if a state drops below B.  The code's success count must be
>= the exact first success (its test is conservative)."""
from fractions import Fraction as Fr
B = 2075 * 2**60; F = 2**30; theta = Fr(5488, 10000)
hi0 = 2075 * F * 10000 // 5488
n = ok = early = below = 0; worst = 0
for line in open("singletons.txt"):
    if not line.startswith("S "): continue
    _, xs, j0, k0, s0, kc = line.split(); x = int(xs); kc = int(kc)
    n += 1
    assert x % 2 == 1 and B <= x and (x >> 30) <= hi0
    u, tot, m, res = x, Fr(0), 0, None
    for step in range(220):
        if u < B: res = ("below", m); break
        if u % 2:
            tot += Fr(B, u); m += 1
            if tot <= theta * m: res = ("ok", m); break
            u = (3*u + 1) // 2
        else: u //= 2
    assert res is not None, x
    if res[0] == "below": below += 1
    else:
        ok += 1; worst = max(worst, res[1])
        assert res[1] <= kc, (x, res, kc)
        if res[1] < kc: early += 1
print("singletons", n, "exact success", ok, "state below B", below, "exact success earlier than code", early, "max m", worst)
