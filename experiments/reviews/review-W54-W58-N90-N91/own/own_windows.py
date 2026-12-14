"""Reviewer's sanity check of W56's probabilistic claim: the random word AAAB (A B U B)^infinity, U fair,
passes W47's window tests.  For window length m and all pairs of start positions 0 <= i < j <= 18m,
report the minimum number of disagreements and of agreements between the two length-m windows, and the
minimum count of each letter in one window.  W47 needs each of these to exceed any fixed R for large m;
W56's bound predicts growth roughly like m/8 (a quarter of positions are free, each disagreeing w.p. 1/2).
Also reports the longest run of one letter.  Light compute: m = 32 ... 256.
"""
import random
random.seed(20261214)
def word(N):
    w = 'AAAB'
    while len(w) < N: w += 'AB' + random.choice('AB') + 'B'
    return w[:N]
for m in (32, 64, 128, 256):
    P = 18*m
    w = word(P + m + 1)
    x = [1 if c == 'B' else 0 for c in w]
    run = best = 1
    for a, b in zip(w, w[1:]):
        run = run + 1 if a == b else 1; best = max(best, run)
    mind = mina = 10**9
    for delta in range(1, P + 1):
        diff = [x[t] ^ x[t + delta] for t in range(P - delta + m)]
        s = sum(diff[:m]); mind = min(mind, s); mina = min(mina, m - s)
        for i in range(1, P - delta + 1):
            s += diff[i + m - 1] - diff[i - 1]
            if s < mind: mind = s
            if m - s < mina: mina = m - s
    ones = sum(x[:m]); mo = ones; mz = m - ones
    for i in range(1, P + 1):
        ones += x[i + m - 1] - x[i - 1]; mo = min(mo, ones); mz = min(mz, m - ones)
    print(f'm={m}: min disagreements {mind}, min agreements {mina}, min B count {mo}, min A count {mz}, longest run {best}', flush=True)
