"""Audit N2477, 'exact use of N2442': on random starts of very large width (where b > 400u, u = 5 log2 b,
so that the record chain of N2442 section 2 is not empty) re-run the chain and test every property that
N2477 quotes, then the comparison back to date a.  Sampling only: a sanity check of the constants
(0.12R gain, 26 sqrt(bu), 9b, 400u) and of the bookkeeping, not a proof."""
import math, random, sys, time
import numpy as np
random.seed(2442)
alpha = math.log2(3); d = 1 - alpha / 2
def lg2(n):
    s = n.bit_length() - 53
    return math.log2(n) if s <= 0 else math.log2(n >> s) + s

def run(b, x):
    u = 5 * math.log2(b)
    a = math.floor(b / d)
    # pass 1: parities up to date `horizon`
    horizon = max(a, 9 * b // 2)
    par = np.zeros(horizon, dtype=np.int8)
    y = x; xa = None
    for t in range(horizon):
        if t == a: xa = y
        if y & 1:
            par[t] = 1; y = (3 * y + 1) >> 1
        else:
            y >>= 1
    if xa is None: xa = y
    q = np.concatenate(([0], np.cumsum(par, dtype=np.int64)))        # q[t] = odd inputs among first t steps
    tt = np.arange(horizon + 1, dtype=np.float64)
    h = tt - alpha * q
    # record chain
    i = 0; blocks = 0; maxdev_test = 0.0
    while True:
        R = b - h[i]
        assert R >= -1e-9
        if not R > 400 * u: break
        n = math.floor(R)
        assert i + n <= horizon, "horizon too short"
        l = np.arange(1, n + 1)
        dev = np.abs(q[i + 1:i + n + 1] - q[i] - l / 2)
        ok = dev.max() <= math.sqrt(u * R)
        if not ok: return dict(good=False)
        maxdev_test = max(maxdev_test, dev.max() / math.sqrt(u * R))
        seg = h[i:i + n + 1]
        j = i + int(seg.argmax())
        gain = h[j] - h[i]
        assert gain > 0.12 * R, ("gain", gain, R)
        assert gain <= n + 1e-9
        assert h[j] >= h[:j + 1].max() - 1e-9, "not a global record"
        Rn = b - h[j]
        assert -1e-9 <= Rn <= 0.88 * R + 1e-9
        i = j; blocks += 1
    tau = i
    assert tau <= 9 * b
    assert b - 400 * u <= h[tau] <= b + 1e-9
    dev_line = np.abs(h[:tau + 1] - d * tt[:tau + 1]).max() if tau > 0 else 0.0
    assert dev_line <= 26 * math.sqrt(b * u)
    assert h[:tau + 1].max() <= b + 1e-9
    # pass 2: x_tau exactly, the affine identity and the record bound  0 <= 2^tau x_tau - 3^q x <= (tau/3) 2^tau
    y = x
    for t in range(tau):
        y = (3 * y + 1) >> 1 if y & 1 else y >> 1
    xt = y
    qt = int(q[tau])
    c = (xt << tau) - 3 ** qt * x
    assert 0 <= 3 * c <= tau << tau, "record bound on the affine offset fails"
    assert lg2(xt) <= math.log2(1 + 4 * b) + 400 * u
    # N2477's bookkeeping
    Stau = 2 * qt - tau; Sa = 2 * int(q[a]) - a
    assert abs(abs(Stau) - 2 * abs(h[tau] - d * tau) / alpha) < 1e-6 * max(1, abs(Stau))
    gap = abs(tau - a)
    assert gap <= (400 * u + 26 * math.sqrt(b * u)) / d + 1
    assert abs(Sa - Stau) <= gap
    assert abs(lg2(xa) - lg2(xt)) <= gap + 1e-6
    lhs = abs(Sa) + lg2(xa)
    rhs = (52 / alpha + 52 / d) * math.sqrt(b * u) + (400 + 800 / d) * u + math.log2(1 + 4 * b) + 2
    assert lhs <= rhs
    return dict(good=True, blocks=blocks, tau=tau, a=a, tau_over_b=tau / b, R_end=b - h[tau], lim=400 * u,
                dev_line=dev_line, dev_bound=26 * math.sqrt(b * u), test_use=maxdev_test,
                lhs=lhs, rhs=rhs, sqrtb=math.sqrt(b), log2xt=lg2(xt), xt_bound=math.log2(1 + 4 * b) + 400 * u, gap=gap,
                gap_bound=(400 * u + 26 * math.sqrt(b * u)) / d + 1)

for b, M in ((40000, 6), (200000, 2)):
    t0 = time.time(); good = 0
    for s in range(M):
        x = random.randrange(1, 1 << b)
        r = run(b, x)
        if not r["good"]:
            print(f"b={b} sample {s}: fails a record test (exceptional start)"); continue
        good += 1
        print(f"b={b} sample {s}: blocks={r['blocks']} tau={r['tau']} (tau/b={r['tau_over_b']:.3f}<=9) a={r['a']} "
              f"R_end={r['R_end']:.0f}<=400u={r['lim']:.0f}; max|h_i-di|={r['dev_line']:.1f}<=26sqrt(bu)={r['dev_bound']:.0f}; "
              f"test (3) used {100*r['test_use']:.1f}% of sqrt(uR); log2 x_tau={r['log2xt']:.0f}<={r['xt_bound']:.0f}; "
              f"|tau-a|={r['gap']}<={r['gap_bound']:.0f}; |S_a|+log2 x_a={r['lhs']:.1f} (={r['lhs']/r['sqrtb']:.2f} sqrt b) <= {r['rhs']:.0f}")
    print(f"b={b}: {good}/{M} samples good, all quoted properties hold on them; {time.time()-t0:.1f}s")
