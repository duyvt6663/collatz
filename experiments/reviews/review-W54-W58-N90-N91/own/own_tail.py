"""Reviewer's independent computation of M_n (W57): least positive u whose iterates under
F(u) = ceil(9u/8) give n letters in {A (digit 0), B (digit 1)} with no two adjacent A.

Derivation (own): 8 u_{i+1} = 9 u_i + d_i, so 8^n u_n = 9^n u_0 + sum_i d_i 8^i 9^(n-1-i) and
u_0 == -sum_i d_i 8^i 9^(-i-1) (mod 8^n); the n digits are a bijective function of u_0 mod 8^n.
Split at h: the left digits fix l0 = u mod 8^h and a carry q_L; the right digits contribute
R' = (sum_{i>=h} d_i w_i)/8^h, so u = l0 + 8^h * ((q_L - R') mod 8^(n-h)).  Minimise the high part first.
Different split points and a different join from W58's two programs.  Brute force for n <= 18.
"""
import sys, bisect, itertools

def F(u): return -((-9*u)//8)

def letters(u, n):
    s = ''
    for _ in range(n):
        d = 8*F(u) - 9*u
        if d not in (0, 1): return None
        if d == 0 and s.endswith('A'): return None
        s += 'AB'[d]; u = F(u)
    return s

def words(L, first_free=True):
    """no-00 binary strings of length L as tuples"""
    def rec(pre):
        if len(pre) == L: yield pre; return
        for d in (0, 1):
            if d == 0 and pre and pre[-1] == 0: continue
            yield from rec(pre + (d,))
    yield from rec(())

def M(n, h):
    N = 8**n
    w = [(-pow(8, i) * pow(9, -(i+1), N)) % N for i in range(n)]   # u = sum d_i w_i mod N
    H = 8**h; Q = 8**(n-h)
    right = {0: [], 1: []}
    for t in words(n-h):
        R = sum(w[h+i] for i, d in enumerate(t) if d) % N
        assert R % H == 0
        right[t[0]].append(R // H)
    for k in right: right[k].sort()
    best = None
    for t in words(h):
        Lsum = sum(w[i] for i, d in enumerate(t) if d) % N
        l0 = Lsum % H; qL = (Lsum // H) % Q          # u = Lsum + R  (mod N)
        for f in (0, 1):
            if f == 0 and t[-1] == 0: continue
            pool = right[f]
            # high part = (qL + R') mod Q ; want the smallest value (with u > 0)
            i = bisect.bisect_left(pool, (Q - qL) % Q)
            cands = []
            if i < len(pool): cands.append((qL + pool[i]) % Q)
            if pool: cands.append((qL + pool[0]) % Q)
            for hi in cands:
                u = l0 + H*hi
                if u == 0: continue
                if best is None or u < best: best = u
    return best

def brute(n):
    """least u by lifting base-8 digits of u one at a time (2 choices per letter)"""
    best = None
    def rec(u, j, last):
        nonlocal best
        if j == n:
            v = u if u else 8**n
            if best is None or v < best: best = v
            return
        v = u
        for _ in range(j): v = F(v)
        for d in (0, 1):
            if d == 0 and last == 0: continue
            for c in range(8):
                uu = u + c*8**j
                vv = uu
                for _ in range(j): vv = F(vv)
                if 8*F(vv) - 9*vv == d: rec(uu, j+1, d); break
    rec(0, 0, None)
    return best

if __name__ == '__main__':
    for n in range(2, 19):
        a, b, c = brute(n), M(n, n//2), M(n, max(1, n//3))
        assert a == b == c, (n, a, b, c)
    print('brute == MITM(n/2) == MITM(n/3) for n = 2..18', flush=True)
    prev = 0
    for n in range(2, 41):
        m = M(n, n//2)
        assert m >= prev and letters(m, n) is not None
        prev = m
    print('M_n nondecreasing and realised for n = 2..40', flush=True)
    m56a = M(56, 26); print('M_56 split 26/30 =', m56a, flush=True)
    m56b = M(56, 31); print('M_56 split 31/25 =', m56b, flush=True)
    claimed = 1757005233341168997617774376331015505287
    print('equal to W57 value:', m56a == m56b == claimed)
    print('letters(M_56, 56) =', letters(claimed, 56))
    print('letters(M_56, 57) =', letters(claimed, 57))
    print('letters(M_56, 58) =', letters(claimed, 58))
    m57 = M(57, 27); print('M_57 =', m57, ' equals M_56:', m57 == claimed, flush=True)
    m58 = M(58, 28); print('M_58 =', m58, ' > M_56:', m58 > claimed, ' ratio M_58/M_56 = %.3f' % (m58/claimed), flush=True)
    print('residues of 64 allowing a pair:', [u for u in range(64) if letters(u + 64*7, 2) is not None])
    # sign: the fixed point u = -1 of F realises BB... forever (x = 2u-5 = -7 is the negative cycle -7 -> -10 -> -5)
    print('F(-1) =', F(-1), ' (-1) mod 64 =', (-1) % 64)
