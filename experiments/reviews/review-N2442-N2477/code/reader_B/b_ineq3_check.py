"""Audit N2477 inequality (3):
      delta*H - 2 log2 z - 2001 <= S_{a+L}(x) - S_a(x) <= H + 1,
   z = T^a x, tau = first visit to 1, H = min(L, (tau-a)_+).
   Exhaustive over 1 <= x < 2^14 and a full grid of windows; everything recomputed from the definitions."""
import math, sys, time
import numpy as np

B = int(sys.argv[1]) if len(sys.argv) > 1 else 14
AMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 200
LMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 600
EXTRA_L = [800, 1000, 1001, 1500]
N = 1 << B
lam = math.log2(3 + 1 / 4096)
delta = 2 / lam - 1
d2 = 2 / math.log2(3.5) - 1
d3 = 2 / math.log2(10 / 3) - 1
TMAX = AMAX + max(LMAX, max(EXTRA_L))

x0 = np.arange(1, N, dtype=np.int64)
X = x0.copy()
S = np.zeros(N - 1, dtype=np.int32)
tau = np.full(N - 1, -1, dtype=np.int64)
Xs = np.empty((AMAX + 1, N - 1), dtype=np.int64)      # T^a x for a <= AMAX
Ss = np.empty((TMAX + 1, N - 1), dtype=np.int16)      # S_t(x)
peak = 0
for t in range(TMAX + 1):
    if t <= AMAX:
        Xs[t] = X
    Ss[t] = S
    hit = (X == 1) & (tau < 0)
    tau[hit] = t
    odd = (X & 1).astype(bool)
    S = S + np.where(odd, 1, -1).astype(np.int32)
    X = np.where(odd, (3 * X + 1) // 2, X // 2)
    peak = max(peak, int(X.max()))
assert (tau >= 0).all(), "some start below 2^B did not reach 1 within TMAX"
print(f"B={B}: starts 1..{N-1}; max first-visit time tau = {int(tau.max())} (x={int(x0[tau.argmax()])}); peak value {peak} < 2^63")
# cross-check of the cycle convention against the stored S: after tau the increments alternate +1,-1
chk = np.where((TMAX - tau) % 2 == 1, 1, 0) + Ss[tau.clip(max=TMAX), np.arange(N - 1)]
assert (chk == Ss[TMAX]).all()

best = dict(lo=(1e18,), up=(1e18,), c1=(-1e18,), c2=(-1e18,), f2=(1e18,), f3=(1e18,), f2b=(1e18,))
cases = dict(tau_le_a_z1=0, tau_le_a_z2=0, a_lt_tau_le_aL=0, tau_gt_aL=0)
nwin = 0
t0 = time.time()
Lvals = list(range(0, LMAX + 1)) + EXTRA_L
for a in range(0, AMAX + 1):
    z = Xs[a]
    lz = np.log2(z.astype(np.float64))
    rem = np.maximum(tau - a, 0)
    Sa = Ss[a].astype(np.int32)
    for L in Lvals:
        H = np.minimum(L, rem)
        Sd = Ss[a + L].astype(np.int32) - Sa
        lo = Sd - (delta * H - 2 * lz - 2001)
        up = (H + 1) - Sd
        c1 = delta * H - 2 * lz - Sd
        c2 = delta * H - (1 + delta) * lz - Sd
        f2 = Sd - (d2 * H - (1 + d2) * lz - 1)        # floor 2, multiplier 3+1/2, coefficient (1+d2) on log z
        f2b = Sd - (d2 * H - 2 * lz - 1)              # same with the coefficient 2 of (3)
        f3 = Sd - (d3 * H - (1 + d3) * lz - 1)        # floor 2, multiplier 3+1/3
        for name, arr, sense in (("lo", lo, min), ("up", up, min), ("c1", c1, max), ("c2", c2, max), ("f2", f2, min), ("f2b", f2b, min), ("f3", f3, min)):
            i = int(arr.argmin() if sense is min else arr.argmax())
            v = float(arr[i])
            if (sense is min and v < best[name][0]) or (sense is max and v > best[name][0]):
                best[name] = (v, int(x0[i]), a, L, int(z[i]), int(H[i]), int(Sd[i]), int(tau[i]))
        nwin += 1
        if L in (0, 1, 2, 3, 7, 50, 600):
            cases["tau_le_a_z1"] += int(((tau <= a) & (z == 1)).sum())
            cases["tau_le_a_z2"] += int(((tau <= a) & (z == 2)).sum())
            cases["a_lt_tau_le_aL"] += int(((tau > a) & (tau <= a + L)).sum())
            cases["tau_gt_aL"] += int((tau > a + L).sum())
assert best["lo"][0] >= 0 and best["up"][0] >= 0, "INEQUALITY (3) VIOLATED"
print(f"windows checked: a=0..{AMAX}, L in 0..{LMAX} and {EXTRA_L}: {nwin} windows x {N-1} starts = {nwin*(N-1)} instances, {time.time()-t0:.1f}s")
print("case coverage on a subsample of L (instances):", cases)
fmt = lambda t: f"value {t[0]:.6f} at x={t[1]}, a={t[2]}, L={t[3]}, z={t[4]}, H={t[5]}, S_(a+L)-S_a={t[6]}, tau={t[7]}"
print("(3) lower bound: smallest slack  [S_diff - (delta H - 2log2 z - 2001)] :", fmt(best["lo"]))
print("(3) upper bound: smallest slack  [(H+1) - S_diff]                      :", fmt(best["up"]))
print("constant actually needed with coefficient 2 on log2 z: max(delta H - 2 log2 z - S_diff)      :", fmt(best["c1"]))
print("constant actually needed with coefficient (1+delta)  : max(delta H - (1+delta)log2 z - S_diff):", fmt(best["c2"]))
print(f"floor-2 variant, d2=2/log2(3.5)-1={d2:.6f}: min[S_diff-(d2 H-(1+d2)log2 z-1)]:", fmt(best["f2"]))
print(f"floor-2 variant with coefficient 2 on log2 z:        min[S_diff-(d2 H-2log2 z-1)]   :", fmt(best["f2b"]))
print(f"floor-2 variant, d3=2/log2(10/3)-1={d3:.6f}: min[S_diff-(d3 H-(1+d3)log2 z-1)]:", fmt(best["f3"]))
assert best["f2"][0] >= -1e-9 and best["f3"][0] >= -1e-9 and best["f2b"][0] >= -1e-9
print("ALL CHECKS PASSED")
