"""Audit N2477 inequality (3) on large random starts (pure Python integers), including the
intermediate quantities of its proof: the stopped length h (first time below 4096), the odd count k,
h <= log2 z + k*log2(3+1/4096), H-h <= 1000 (true bound 150)."""
import math, random
random.seed(2477)
lam = math.log2(3 + 1 / 4096)
delta = 2 / lam - 1
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def lg2(n):                     # exact enough log2 for big ints
    s = n.bit_length() - 53
    return math.log2(n) if s <= 0 else math.log2(n >> s) + s
stats = dict(inst=0, lo=1e18, up=1e18, maxHh=0, min_h_gap=1e18, c1=-1e18, c2=-1e18, cases=[0, 0, 0])
worst = {}
for trial in range(1500):
    bits = random.choice([20, 30, 40, 64, 100, 200, 400])
    x = random.getrandbits(bits) | (1 << (bits - 1))
    if trial % 7 == 0:                      # adversarial shapes: 2^m-1 (long odd runs), 2^m, 2^m+1
        m = random.randint(13, 300); x = random.choice([(1 << m) - 1, 1 << m, (1 << m) + 1, 3 * (1 << m) - 1])
    orb = [x]
    while orb[-1] != 1:
        orb.append(T(orb[-1]))
    tau = len(orb) - 1
    par = [v & 1 for v in orb]
    pre = [0]
    for p in par[:-1]:
        pre.append(pre[-1] + (1 if p else -1))            # pre[t] = S_t for t <= tau
    def S(t):
        return pre[t] if t <= tau else pre[tau] + ((t - tau) % 2)
    def Xat(t):
        return orb[t] if t <= tau else (1 if (t - tau) % 2 == 0 else 2)
    for _ in range(300):
        a = random.randint(0, tau + 5)
        L = random.choice([0, 1, 2, 3, random.randint(0, 40), random.randint(0, tau + 50), random.randint(0, 3000)])
        z = Xat(a)
        H = min(L, max(tau - a, 0))
        Sd = S(a + L) - S(a)
        lz = lg2(z)
        lo = Sd - (delta * H - 2 * lz - 2001)
        up = H + 1 - Sd
        assert lo >= 0 and up >= 0, (x, a, L)
        # proof internals
        h = 0; k = 0
        while h < H and Xat(a + h) >= 4096:
            k += Xat(a + h) & 1; h += 1
        assert h <= lz + k * lam + 1e-9, (x, a, L, h, k)
        assert H - h <= 1000
        assert 2 * k - h >= delta * h - (1 + delta) * lz - 1e-9
        stats["inst"] += 1
        stats["lo"] = min(stats["lo"], lo); stats["up"] = min(stats["up"], up)
        stats["maxHh"] = max(stats["maxHh"], H - h)
        stats["min_h_gap"] = min(stats["min_h_gap"], lz + k * lam - h)
        c1 = delta * H - 2 * lz - Sd; c2 = delta * H - (1 + delta) * lz - Sd
        if c2 > stats["c2"]:
            stats["c2"] = c2; worst["c2"] = (x.bit_length(), a, L, H, Sd, round(lz, 3))
        stats["c1"] = max(stats["c1"], c1)
        stats["cases"][0 if tau <= a else (1 if tau <= a + L else 2)] += 1
print("instances:", stats["inst"], " cases [tau<=a, a<tau<=a+L, tau>a+L]:", stats["cases"])
print("smallest lower slack %.4f, smallest upper slack %d" % (stats["lo"], stats["up"]))
print("max H-h observed:", stats["maxHh"], "(claimed <=1000; floor check gives <=150)")
print("min of log2 z + k*log2(3+1/4096) - h: %.6f (must be >=0)" % stats["min_h_gap"])
print("max(delta H - 2log2 z - S_diff) = %.4f ; max(delta H - (1+delta) log2 z - S_diff) = %.4f at (bits,a,L,H,Sdiff,log2 z)=%s" % (stats["c1"], stats["c2"], worst["c2"]))
print("ALL CHECKS PASSED")
