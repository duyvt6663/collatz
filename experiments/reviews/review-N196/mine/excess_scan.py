#!/usr/bin/env python3
"""Finite sanity scans of N196 (1) and (2), both signs (referee review-N196).
These cannot test an o(N) statement; they look for large finite violations and show where
the height hypothesis and the coefficient 1 on log|y0| bite.
 (i)  exhaustive: every start 0 < |y0| < 2^16 (and separately 2^12 <= |y0| < 2^16), d = 1, both signs (negative y0 = 3x-1 mirror):
      N_max = longest prefix with all |y_j| >= 2^(delta N), delta = 0.1; at N = N_max and
      theta in {0.1, 0.25, 0.5}, excess (N-k) - log2|y0| - a p_N(k).
 (ii) slot patterns U U, U V U, U V U V, U U V U U, U V W U V W: least signed |y0| realising
      the word, excess m - log2|y0| - a * sum of distinct slot lengths, with and without the
      height filter min|y_j| >= 2^(0.1 m).
 (iii) tightness of the coefficient 1 on log|y0| in (2): y0 = 2^H - 1 (and mirror -(2^H+1))
      follow the short word '1' H times."""
import math, random
A = math.log2(3)
random.seed(19601)

def step(y, d=1):
    return y // 2 if y % 2 == 0 else (3 * y + d) // 2

def pN(w, k):
    return len({w[i:i + k] for i in range(len(w) - k + 1)})

def scan(sign, H=16, delta=0.1, cap=400, lo=1):
    best = {t: (-1e9, None) for t in (0.1, 0.25, 0.5)}
    longest = (0, None)
    for x in range(lo, 1 << H):
        y0 = sign * x
        ys = [y0]; bits = []
        N = 0; mn = abs(y0)
        while N < cap:
            y = ys[-1]
            bits.append('1' if y & 1 else '0')
            ys.append(step(y))
            mn2 = min(mn, abs(ys[-1]))
            if mn2 < 2 ** (delta * (N + 1)): break
            mn = mn2; N += 1
        if N < 10: continue
        if N > longest[0]: longest = (N, y0)
        w = ''.join(bits[:N])
        for t in best:
            k = max(1, int(t * N))
            e = (N - k) - math.log2(abs(y0)) - A * pN(w, k)
            if e > best[t][0]: best[t] = (e, (y0, N, k))
    return best, longest

def realize(word, d=1):
    x = 0
    for i in range(len(word)):
        y = x
        for j in range(i): y = step(y, d)
        if y % 2 != word[i]: x += 1 << i
    m = len(word)
    if x > (1 << (m - 1)): x -= 1 << m  # least signed representative
    return x

def patterns(trials=4000):
    pats = {'UU': 'UU', 'UVU': 'UVU', 'UVUV': 'UVUV', 'UUVUU': 'UUVUU', 'UVWUVW': 'UVWUVW'}
    res = {}
    for name, pat in pats.items():
        bestall = (-1e9, None); besthigh = (-1e9, None); nhigh = 0
        for _ in range(trials):
            sl = {c: [random.randint(0, 1) for _ in range(random.randint(2, 9))] for c in set(pat)}
            word = sum((sl[c] for c in pat), [])
            m = len(word)
            y0 = realize(word)
            if y0 == 0: continue
            ys = [y0]
            for b in word: ys.append(step(ys[-1]))
            cost = A * sum(len(v) for v in sl.values())
            e = m - math.log2(abs(y0)) - cost
            if e > bestall[0]: bestall = (e, (y0, ''.join(map(str, word))))
            if min(abs(v) for v in ys) >= 2 ** (0.1 * m):
                nhigh += 1
                if e > besthigh[0]: besthigh = (e, (y0, ''.join(map(str, word))))
        res[name] = (bestall, besthigh, nhigh)
    return res

if __name__ == '__main__':
    for (sign, nm), lo in [(s, l) for l in (1, 1 << 12) for s in ((1, '3x+1 (y0>0)'), (-1, '3x-1 mirror (y0<0)'))]:
        best, longest = scan(sign, lo=lo)
        print(f'(i) {nm}, {lo} <= |y0| < 2^16: longest high prefix N_max = {longest[0]} at y0 = {longest[1]}')
        for t, (e, arg) in best.items():
            print(f'    theta={t}: max excess (N-k)-log2|y0|-a*p_N(k) = {e:.2f} at (y0,N,k)={arg}')
    for name, (ba, bh, nh) in patterns().items():
        print(f'(ii) {name}: max excess all = {ba[0]:.2f} (y0={ba[1][0]}); '
              f'with height filter ({nh} cases) = {bh[0]:.2f}' + (f' (y0={bh[1][0]})' if bh[1] else ''))
    for H in (10, 20, 40, 80, 160):
        for y0 in (2 ** H - 1, -(2 ** H + 1)):
            y = y0; m = 0
            while y & 1 and m < 10 * H:
                y = step(y); m += 1
            print(f'(iii) H={H} y0={"2^H-1" if y0 > 0 else "-(2^H+1)"}: runs of 1 = {m}, m - log2|y0| = {m - math.log2(abs(y0)):+.2e}')
