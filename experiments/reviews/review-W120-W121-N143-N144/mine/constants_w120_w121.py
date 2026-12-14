#!/usr/bin/env python3
"""Constants of W121 recomputed from my integer lists, the density numbers, and W120's
weight inequalities and table on actual integers (both signs)."""
import pickle, math, random
from fractions import Fraction as F
D, E, R, _ = pickle.load(open("lists_plus.pkl", "rb"))
Dm, Em, Rm, _ = pickle.load(open("lists_minus.pkl", "rb"))
assert (sorted(D), sorted(E), sorted(R)) == (sorted(Dm), sorted(Em), sorted(Rm))
print("lists identical for 3n+1 and 3n-1:", len(D), len(E), len(R))
D, E, R = set(D), set(E), set(R)
def consts(t, d):
    A = sum(t ** sum(w) for w in D)
    Z = sum(t ** (sum(w) + 1) for w in R) + sum(t ** (sum(w) + 8) for w in E - R)
    G = A + A * A * t / (1 - Z) * (1 + A * t / (1 - t))      # my reading of the grammar
    r = G * t / (1 - t) / 2 ** d
    C = 1 / (1 - t) + t / (1 - t) ** 2 * G / (1 - r)
    K = A + A * A * t * (1 + A * t / (1 - t))
    fixed = 1 + K * t / (1 - t) ** 2
    return A, Z, G, r, C, K, fixed
for num, d in [(5750, 10), (5780, 13), (5785, 15)]:
    t = F(num, 10000)
    A, Z, G, r, C, K, fixed = consts(t, d)
    assert Z < 1 and r < 1 and C < 2 ** 20 and fixed < 54
    print(f"t={float(t)} d={d}: A={float(A):.4f} Z={float(Z):.6f} G={float(G):.2f} r={float(r):.4f} C={float(C):.1f} (2^20={2**20}) fixed-length={float(fixed):.3f}")
# where Z hits 1: best t for this grammar
lo, hi = 0.5, 0.6
for _ in range(60):
    mid = (lo + hi) / 2
    Z = sum(mid ** (sum(w) + 1) for w in R) + sum(mid ** (sum(w) + 8) for w in E - R)
    lo, hi = (mid, hi) if Z < 1 else (lo, mid)
print("Z(t)=1 at t*=%.6f -> P limit 1/(-log2 t*) = %.5f, s-limit %.6f" % (lo, -1 / math.log2(lo), -math.log2(lo)))
for P in (1.2, 1.25):
    vals = [((1 / P + math.log2(t)) / d) for t, d in [(.575, 10), (.578, 13), (.5785, 15)]]
    print("P", P, ["%.5f%%" % (100 * v) for v in vals], "max %.5f%%" % (100 * max(vals)))
print("P threshold 1/(-log2 .5785) = %.6f ; s threshold -log2 .5785 = %.6f" % (-1 / math.log2(.5785), -math.log2(.5785)))
Nn = 217976794617
for t, d in [(.575, 10), (.578, 13), (.5785, 15)]:
    print("n=103, m=N:", "log2 m - 20 + n log2 t = %.2f" % (math.log2(Nn) - 20 + 103 * math.log2(t)))
# the window-to-density limit, numerically, for a pretend sequence
for N in (10 ** 6, 10 ** 12, 10 ** 30, 10 ** 100):
    P, eps, t, d = 1.2, 1e-9, .575, 10
    n = math.ceil((P + eps) * math.log2(N)); m = N - n
    print("N=1e%d bound M_N/N >= %.6f" % (round(math.log10(N)), m / (d * n * N) * (math.log2(m) - 20 + n * math.log2(t))))

# ---- W120 on actual integers, both signs ----
def make_T(e):
    return lambda x: (3 * x + e) // 2 if x % 2 else x // 2
for e in (1, -1):
    T = make_T(e)
    alt = lambda y: 3 * y + 2 * e
    # alternative ending: y with p odd steps to a = 2 mod 4, then even, odd; alt(y) p odd then two evens
    cnt = 0
    for y in range(3, 400001, 2):  # y=1 is a fixed point of the 3n-1 map
        z, p = y, 0
        while z % 2: z = T(z); p += 1
        if z % 4 != 2: continue
        a = z
        yy, cy = y, 0
        for _ in range(p + 2): cy += yy % 2; yy = T(yy)
        zz, cz = alt(y), 0
        for _ in range(p + 2): cz += zz % 2; zz = T(zz)
        assert yy == zz == (3 * a + 2 * e) // 4 and cz == cy - 1 and cy == p + 1, (e, y)
        cnt += 1
    print("sign", e, "alternative ending verified on", cnt, "odd y < 400001")
    # recovery weight: sum_{recovery} B/x <= 15 B/y + 6 sum_J B/x  (gaps 1 and 2 only)
    random.seed(7 + e)
    worst = 0.0
    for trial in range(5000):
        k = random.randrange(1, 40)
        word = [random.choice((1, 2)) for _ in range(k)]
        bits = []
        for g in word: bits += [1] + [0] * (g - 1)
        bits += [1]
        x = 0
        for i in range(len(bits)):
            yv = x
            for _ in range(i): yv = T(yv)
            if yv % 2 != bits[i]: x += 1 << i
            if i > 90: break
        x += (1 << len(bits)) * random.randrange(1, 1 << random.choice((2, 10, 60)))
        vals = [x]; xv = x
        for g in word:
            for _ in range(g): xv = T(xv)
            vals.append(xv)
        lhs = sum(1.0 / v for v in vals)
        excess, rec, J = 0, 0, 0.0
        for g, v in zip(word, vals):
            excess += 1 if g == 2 else -1
            if g == 2 and excess > rec:
                rec = excess; J += 1.0 / v
        rhs = 15.0 / vals[0] + 6 * J
        worst = max(worst, lhs / rhs)
    print("sign", e, "recovery bound: max lhs/rhs over 5000 random words = %.6f" % worst)
    # descent: r twos before y cost <= 3(1-(3/4)^r) B/(y-1)
    worst = 0
    for y in range(3, 200001, 2):
        x, tot = y, 0.0
        for r in range(1, 6):
            # predecessor through a 2-gap: x' with (3x'+e)/4 = x
            if (4 * x - e) % 3: break
            x = (4 * x - e) // 3
            if x % 2 == 0: break
            tot += 1.0 / x
            worst = max(worst, tot / (3 * (1 - 0.75 ** r) / (y - 1)))
    print("sign", e, "descent bound: max ratio %.6f" % worst)
# W120 constants
print("111/64 =", F(3) * (1 - F(3, 4) ** 3), " 3/4 =", F(3) * (1 - F(3, 4)))
