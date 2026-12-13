#!/usr/bin/env python3
"""Control test of N13 section 2 on real cycles of x -> (3x+k)/2^a (odd steps),
including the 3n-1 control (k=-1: cycles through 1, 5, 17).

For every cycle found we check, with the cycle's own L/K = tP/tQ:
  (A) h_i are nonnegative integers and h_i + r_i - 2E <= y_i <= h_i + r_i,
  (B) mean(M/x_i) <= e^{2D} (1/(2 ln 2) + 1/Q - U),
  (C) the end inequality M < |k| Q/(3 delta) * mean(M/x_i) * corr, where corr = 1 for k>0
      and 3M/(3M-1) for k=-1 (since -ln(1-v) <= v/(1-v)),
and print the resulting upper bound on M next to the true M. A correct lemma must never
produce a bound below a known cycle's minimum.
"""
import math
from math import gcd, log, floor

LN2, LN3 = log(2), log(3)


def odd_step(x, k):
    y = 3 * x + k
    a = 0
    while y % 2 == 0:
        y //= 2; a += 1
    return y, a


def cycles_for(k, xmax, maxsteps=2000, cap=10**15):
    found = []
    for x0 in range(1, xmax, 2):
        if x0 % 3 == 0 and k % 3 != 0:
            pass
        x, seq, xs = x0, [], []
        for _ in range(maxsteps):
            xs.append(x)
            x, a = odd_step(x, k)
            seq.append(a)
            if x == x0:
                found.append((xs, seq)); break
            if x < x0 or x > cap or x <= 0:
                break
    return found


def check(xs, seq, k):
    K, L = len(xs), sum(seq)
    t = gcd(K, L); P, Q = L // t, K // t
    M = xs[0]
    D = abs(L * LN2 - K * LN3)
    delta = D / t
    E = D / LN2
    tol = 1e-9
    ok = True
    us = []; inv = []
    s = 0
    for i in range(K):
        y = math.log2(xs[i] / M)
        v = i * P / Q + E
        r = v - floor(v)
        h = floor(v) - s
        if h < 0 or not (h + r - 2 * E - tol <= y <= h + r + tol):
            ok = False
        us.append(2 ** (-r) * (1 - 2 ** (-h)))
        inv.append(M / xs[i])
        s += seq[i]
    U = sum(us) / K
    mean = sum(inv) / K
    rhsB = math.exp(2 * D) * (1 / (2 * LN2) + 1 / Q - U)
    okB = mean <= rhsB + tol
    corr = 1.0 if k > 0 else 3 * M / (3 * M - 1)
    Mbound = abs(k) * Q / (3 * delta) * mean * corr
    okC = M < Mbound * (1 + 1e-12)
    Mbound_grid = abs(k) * Q / (3 * delta) * rhsB * corr   # the bound the lemma would use with exact U
    return dict(k=k, M=M, K=K, L=L, t=t, U=U, mean=mean, rhsB=rhsB, A=ok, B=okB, C=okC,
                Mbound=Mbound, Mbound_grid=Mbound_grid, eliahou=abs(k) * Q / (3 * delta) * corr)


if __name__ == '__main__':
    rows = []
    for (xs, seq) in cycles_for(-1, 2000):
        rows.append(check(xs, seq, -1))
    print('3n-1 control (k=-1):')
    for r in rows:
        print('  M=%d K=%d L=%d  U=%.4f mean(M/x)=%.4f  bound-with-actual-mean=%.2f  grid-bound=%.2f  Eliahou=%.2f  A=%s B=%s C=%s'
              % (r['M'], r['K'], r['L'], r['U'], r['mean'], r['Mbound'], r['Mbound_grid'], r['eliahou'], r['A'], r['B'], r['C']))
    allr = list(rows)
    for k in [1] + [k for k in range(5, 400, 2) if k % 3]:
        for (xs, seq) in cycles_for(k, 4000):
            allr.append(check(xs, seq, k))
    fails = [r for r in allr if not (r['A'] and r['B'] and r['C'])]
    print('cycles checked (k=-1, 1, 5..397):', len(allr), ' failures:', len(fails))
    for r in fails[:10]:
        print('  FAIL', r)
    big = sorted(allr, key=lambda r: -r['K'])[:8]
    print('largest-K cycles found:')
    for r in big:
        print('  k=%d M=%d K=%d L=%d t=%d U=%.4f mean=%.4f M/(Eliahou bound)=%.3f M/(grid bound)=%.3f'
              % (r['k'], r['M'], r['K'], r['L'], r['t'], r['U'], r['mean'], r['M'] / r['eliahou'], r['M'] / r['Mbound_grid']))
    import statistics
    Us = [r['U'] for r in allr if r['K'] >= 10]
    if Us:
        print('cycles with K>=10:', len(Us), ' U min/median: %.4f %.4f' % (min(Us), statistics.median(Us)),
              ' share with U<0.06695: %.3f' % (sum(u < 0.06695 for u in Us) / len(Us)))
