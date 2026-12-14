"""W43 asymptotic checks (independent).
(1) W33 word count: words of length n with 3^(a_j+1) > 2^j for all j<=n (the condition every start
    whose first n values exceed B must meet), compared with 2^(Hn)/n^1.5.
(2) The coarse growing-height bound: for 100<=k<=3000 and 1<=h<=k/50, t<=8h, n>=0.8k, p/n<0.83, and
    log2(C(n,p)/n) >= Hk-26h-15-1.5log2(k)-c; report the worst margin."""
from math import log2, lgamma, log, comb
b = log(2)/log(3); H = -b*log2(b)-(1-b)*log2(1-b)
def words(N):
    row = {0: 1}; out = {}
    for j in range(1, N+1):
        new = {}
        for a, c in row.items():
            for a2 in (a, a+1):
                if 3**(a2+1) > 2**j:
                    new[a2] = new.get(a2, 0) + c
        row = new
        if j in CHECK: out[j] = sum(row.values())
    return out
CHECK = {10, 20, 29, 50, 100, 200, 400, 800, 1200}
w = words(max(CHECK))
for n in sorted(CHECK):
    c = w[n]
    print('n', n, 'words', c if n < 60 else '~2^%.2f' % log2(c), 'ratio to 2^(Hn)/n^1.5 = %.4f' % (c / 2**(H*n) * n**1.5 if n < 1000 else 2**(log2(c) - H*n + 1.5*log2(n))))
def tlen(h):
    t = 0
    while True:
        ones = t - t//4
        if 15 * 3**ones > 16 * 2**(t+h): return t
        t += 1
worst = None; bad = 0
for k in range(100, 3001):
    for h in range(1, k//50 + 1):
        t = tlen(h); n = k - t - 4
        p = 0
        p = -(-(b*(k+h)).__floor__()-1)  # placeholder, recomputed exactly below
        p = int(b*(k+h)) + 1
        while 3**(p-1) >= 2**(k+h): p -= 1
        while 3**p < 2**(k+h): p += 1
        if not (t <= 8*h and n >= 0.8*k and p/n < 0.83 and p <= n): bad += 1
        lc = (lgamma(n+1)-lgamma(p+1)-lgamma(n-p+1))/log(2) - log2(n)
        m = lc - (H*k - 26*h - 15) + 1.5*log2(k)
        if worst is None or m < worst[0]: worst = (m, k, h)
print('coarse-bound hypotheses failing:', bad, ' worst margin log2(C(n,p)/n) - (Hk-26h-15) + 1.5log2 k = %.3f at k=%d h=%d' % worst)
