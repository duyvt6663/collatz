#!/usr/bin/env python3
"""Cross-check the (height, cost) DP of recount.py against direct enumeration
of exponent sequences on small windows, for the real P/Q and for toy P/Q."""
import itertools, sys
from collections import defaultdict
import recount as R


def dp(P, Q, n, cap, scale, z, w):
    f = [(z + j * P) // Q for j in range(n + 1)]
    Rr = [z + j * P - Q * f[j] + (w - z) for j in range(n + 1)]
    def cost(H, Rj):
        return 0 if H == 0 else (scale * ((1 << H) - 1) * Q) // ((1 << H) * (Q + Rj))
    st = {(0, 0): 1}
    for j in range(1, n + 1):
        ns = defaultdict(int)
        for (h, c), m in st.items():
            for H in range(h + f[j] - f[j - 1]):
                cc = c + cost(H, Rr[j])
                if cc < cap:
                    ns[(H, cc)] += m
        st = ns
    return dict(st), f, Rr, cost


def brute(P, Q, n, cap, scale, z, w):
    _, f, Rr, cost = dp(P, Q, 1, cap, scale, z, w)
    f = [(z + j * P) // Q for j in range(n + 1)]
    Rr = [z + j * P - Q * f[j] + (w - z) for j in range(n + 1)]
    out = defaultdict(int)
    amax = 2 * n + 2
    for seq in itertools.product(range(1, amax + 1), repeat=n):
        h, c, ok = 0, 0, True
        for j, aj in enumerate(seq, start=1):
            H = h + f[j] - f[j - 1] - aj   # height after this exponent
            if H < 0:
                ok = False; break
            c += cost(H, Rr[j])
            if c >= cap:
                ok = False; break
            h = H
        if ok:
            out[(h, c)] += 1
    return dict(out)


def cuts(P, Q, n):
    cs = sorted(set([(-j * P) % Q for j in range(n + 1)] + [Q]))
    return list(zip(cs[:-1], cs[1:]))


if __name__ == '__main__':
    bad = 0; checked = 0
    cases = [(R.P, R.Q, 5, 30, 16), (R.P, R.Q, 6, 40, 16), (19, 12, 6, 25, 16), (65, 41, 6, 30, 16), (84, 53, 5, 70, 16)]
    for (P, Q, n, cap, scale) in cases:
        for (z, w) in cuts(P, Q, n):
            d, *_ = dp(P, Q, n, cap, scale, z, w)
            bf = brute(P, Q, n, cap, scale, z, w)
            checked += 1
            if d != bf:
                bad += 1
                print('MISMATCH', P, Q, n, z, w)
    print('intervals checked:', checked, 'mismatches:', bad)
    # recount.window_dp must agree with dp() at full size for one interval
    z, w = R.intervals()[3]
    f, st = R.window_dp(z, w)
    d, *_ = dp(R.P, R.Q, R.NWIN, R.CAP, R.SCALE, z, w)
    print('recount.window_dp == dp at n=44:', dict(st) == d)
