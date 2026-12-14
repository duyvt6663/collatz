"""Referee: exact re-check of 997 singleton finishes sampled by scale_dump.cpp (scale.cpp + print of every
4099th exact check in jobs 5, 335, 665, 995 of 1318).  For each x: x odd, H <= x < H/0.57 + 2^34; iterate T exactly
from step 0 and find the first prefix whose odd inputs satisfy sum H/u <= 0.57 m (alternative A), or the first
state below H (alternative B with depth 0).  The code's resolution must not come before the exact one."""
from fractions import Fraction as F
H = 25250 << 60; G = 1 << 34; th = F(57, 100)
n = okA = okB = early = 0; maxm = 0; maxj = 0
for line in open("singletons.txt"):
    if not line.startswith("S "): continue
    _, xs, j0, k0, kc, jc, why = line.split(); x = int(xs); kc, jc, why = int(kc), int(jc), int(why)
    n += 1
    assert x % 2 == 1 and H <= x < H / th + G
    u, tot, m, res = x, F(0), 0, None
    for j in range(220):
        if u < H: res = ("B", j, m); break
        if u % 2:
            tot += F(H, u); m += 1
            if tot <= th * m: res = ("A", j, m); break
            u = (3*u + 1) // 2
        else: u //= 2
    assert res is not None, x
    if res[0] == "A": okA += 1; maxm = max(maxm, res[2])
    else: okB += 1
    maxj = max(maxj, res[1])
    assert res[1] <= jc, (x, res, jc)
    if res[1] < jc: early += 1
print("singletons", n, "resolved by A", okA, "by a state below H", okB, "exact resolution earlier than code", early, "max m", maxm, "max step", maxj)
