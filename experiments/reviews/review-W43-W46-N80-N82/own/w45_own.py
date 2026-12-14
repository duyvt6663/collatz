"""Independent checks of W45 (local ancestry family). Own enumeration and own construction.
usage: python3 w45_own.py [sign]   (sign -1 = 3x-1 mirror: u = +1 mod B, predecessor (2^(1+e) y + 1)/3)"""
import sys
from math import log2, ceil, comb
from collections import Counter
S = int(sys.argv[1]) if len(sys.argv) > 1 else 1
c = log2(1.5); rho = c*c/(1+2*c)
H2 = lambda p: -p*log2(p)-(1-p)*log2(1-p)

def comps(b, E, P):
    """all lists e_1..e_b >= 0 with sum E, sum floor(e/2) = P and 2^(s+sum_{i<=s} e_i) < 3^s for all s"""
    out = []
    def rec(lst, tot, pr):
        s = len(lst)
        if s and not (1 << (s + tot)) < 3**s: return
        if s == b:
            if tot == E and pr == P: out.append(tuple(lst))
            return
        for e in range(0, E - tot + 1):
            if pr + e//2 > P: break
            rec(lst + [e], tot + e, pr + e//2)
    rec([], 0, 0)
    return out

def block_options(b):
    E = int(c*b)                       # floor(cb); cb is irrational
    while (1 << (b+E+1)) <= 3**b: E += 1
    while (1 << (b+E)) > 3**b: E -= 1
    P = round(rho*b)
    m = E - 2*P
    opts = comps(b, E, P)
    Fb = comb(b, m)*comb(b+P-1, b-1)
    return E, P, m, Fb, opts

def pred(v, e):          # backward group: v -> (2^(1+e) v - S)/3, or None
    w = (v << (1+e)) - S
    return w//3 if w % 3 == 0 else None

def build(k, j, word):
    B = 1 << k; L = B << j; s = len(word)
    # 3-adic lifting step by step: residue r of u mod 3^i keeps y_1..y_i integral
    r, mod = 0, 1
    for i in range(1, s+1):
        for cand in (r, r+mod, r+2*mod):
            v = cand
            okk = True
            for e in word[:i]:
                v = pred(v, e) if v is not None else None
            # v is computed with exact integers only when cand is a true integer residue representative;
            # use rational check instead: integrality of y_i for u = cand (mod 3^i) is a property of cand mod 3^i
            if v is not None:
                r = cand; break
        else:
            raise AssertionError('no lift')
        mod *= 3
    # smallest u >= L, u = -S mod B, u = r mod 3^s, with y_s coprime to 3
    u = L
    step = B*mod
    # first u >= L with u = -S (mod B) and u = r (mod mod)
    while (u + S) % B or (u - r) % mod: u += 1 if step < 64 else 1
    return u

def build_fast(k, j, word):
    B = 1 << k; L = B << j; s = len(word)
    r, mod = 0, 1
    for i in range(1, s+1):
        for cand in (r, r+mod, r+2*mod):
            v = cand
            for e in word[:i]:
                if v is None: break
                v = pred(v, e)
            if v is not None:
                r = cand; break
        else:
            raise AssertionError('no lift')
        mod *= 3
    # CRT: u = -S mod B, u = r mod 3^s ; smallest u >= L, then step by B*3^s until y_s coprime
    t = ((r - (L - S)) * pow(B, -1, mod)) % mod     # u = L - S + B t  (L - S = -S mod B)
    u = L - S + B*t
    if u < L: u += B*mod
    while True:
        v = u
        for e in word: v = pred(v, e)
        if v % 3: break
        u += B*mod
    assert u < 2*L, 'left band'
    for _ in range(2):
        e = 0 if v % 3 == (2 if S == 1 else 1) else 1
        w = pred(v, e)
        if w % 3 == 0:
            w2 = pred(v, e+2); assert w2 == 4*w + S and w2 % 3; e += 2; w = w2
        word = word + (e,); v = w
    return u, word, v

def replay(k, j, u, word):
    B = 1 << k; q = len(word)
    assert 3**(q-1) < (1 << j) <= 3**q
    t = q + sum(word); assert t <= j
    # oldest state: walk back the q groups, then j-t doublings
    v = u
    for e in word: v = pred(v, e)
    v <<= (j - t)
    odd = 0
    for i in range(j + k + 1):
        assert v % 3 and v > B
        if i < j: assert v <= u
        elif i == j: assert v == u
        else: assert v > u
        if i < j and v & 1: odd += 1
        v = (3*v + S)//2 if v & 1 else v//2
    assert odd == q and (u + S) % B == 0 and (B << j) <= u < (B << (j+1))

if __name__ == '__main__':
    print('sign', S)
    lhs = H2(c - 2*rho) + (1+rho)*H2(rho/(1+rho)); rhs = (1+c)*H2(1/(1+c))
    th = c/(1+c); meanpairs = sum((e//2)*(1-th)*th**e for e in range(400))
    print('Stirling identity: %.12f vs %.12f ; rho=%.6f, mean pairs per group under geometric(mean c)=%.6f' % (lhs, rhs, rho, meanpairs))
    beta = 1/(1+c)
    print('per-j exponent beta*(1+c)H2(1/(1+c)) = %.6f = H2(log3 2) = %.6f' % (beta*rhs, H2(beta)))
    w40 = beta*(1 + (1+rho)*H2(rho/(1+rho)))
    print('W40 closed form S_k 2^q C(q+r,r) at r = rho q: per-j exponent %.4f (>1: vacuous against the 2^j band)' % w40)
    for k, j, b in [(6, 31, 8), (6, 44, 8), (29, 44, 8), (29, 50, 10)]:
        q = ceil(j/log2(3)); assert (q-12) % b == 0
        E, P, m, Fb, opts = block_options(b)
        hist = Counter(); ys = {}; pairs = Counter(); nh = 0
        from itertools import product
        for combo in product(opts, repeat=(q-12)//b):
            word = (0,)*10 + sum(combo, ())
            u, full, vq = build_fast(k, j, word)
            replay(k, j, u, full)
            # y_s and the closed form y_s = 2^-Hs u - (1/3) sum 2^(Hi-Hs)
            v = u
            for e in word: v = pred(v, e)
            hist[u] += 1; ys.setdefault(u, set()).add(v); pairs[sum(e//2 for e in full)] += 1; nh += 1
        mult = max(hist.values())
        assert all(len(ys[u]) == hist[u] for u in hist)   # histories sharing u have distinct y_s
        s = q - 2
        print(k, j, q, b, 'E,P,m', (E, P, m), 'F_b', Fb, 'F_b/b>=%d' % (-(-Fb//b)), 'lists', len(opts),
              'histories', nh, 'endpoints', len(hist), 'max mult', mult, 'bound 1+s2^(cb)/3 = %.0f' % (1 + s*2**(c*b)/3),
              'pairs', dict(sorted(pairs.items())))
