# Independent check of the W59 carry test and the W62 overlap rule.
# Residues are built by digit lifting (no modular inverse formula), carries from
# orbit values of the longest prefix's least start. Exhaustive over small words.
import sys, random
from itertools import product

def lift(e):
    """Least shifted start R_n (0 <= R < 8^n) realizing digits e, by base-8 digit lifting.
    Returns (R, digits h, endpoint V of R's orbit after n steps)."""
    R, V, P, h = 0, 0, 1, []          # V = orbit value of R after len(h) steps, P = 9^len(h)
    for n, b in enumerate(e):
        # adding k*8^n to R adds k*9^n to V; 9 = 1 mod 8, so need (V + k) % 8 == b
        k = (b - V) % 8
        R += k * 8**n; V += k * P; h.append(k)
        assert V % 8 == b
        V = (9 * V - b) // 8; P *= 9
    return R, h, V

def orbit(z, e):
    """Orbit values v_0..v_len(e) of z under v -> (9v - e_i)/8 (digits forced)."""
    out = [z]
    for b in e:
        assert z % 8 == b, 'start does not realize word'
        z = (9 * z - b) // 8; out.append(z)
    return out

def first_carry(W, e, d):
    """W = orbit values of the least start of the whole word. r_{i,d} = W_i mod 8^d."""
    M = 8**d
    for i in range(len(e) - d):
        c, rem = divmod(8 * (W[i+1] % M) - 9 * (W[i] % M) + e[i], M)
        assert rem == 0
        if c: return i, c
    return None

def legal(e): return not any(a & b for a, b in zip(e, e[1:]))

if __name__ == '__main__':
    U = 1757005233341168997617774376331015505287
    v = U + 1; e = []
    for _ in range(57): e.append(v % 8); v = 9 * v // 8
    R, h, _ = lift(e); W = orbit(R, e)
    print('winner R57 == U+1:', R == U + 1)
    print('first carries d=40..45:', [first_carry(W, e, d) for d in range(40, 46)])
    print('lower bound 8^54//9^10 =', 8**54 // 9**10, ' ratio', (8**54 // 9**10) / U)

    # (1) c_{0,d} == h_d (mod 8) on random legal words; (2) crossing <=> -8 for actual positive starts
    rng = random.Random(20261214); bad = 0
    for trial in range(300):
        n = rng.randrange(30, 120); e = []
        while len(e) < n:
            b = rng.randrange(2) if not (e and e[-1]) else 0
            e.append(b)
        R, h, _ = lift(e); W = orbit(R, e)
        for d in range(1, n):
            M = 8**d
            c = (8 * (W[1] % M) - 9 * (W[0] % M) + e[0]) // M
            if (c - h[d]) % 8: bad += 1
    print('c_{0,d} = h_d mod 8 violations:', bad)

    # (3) exhaustive: all legal words, n <= NMAX: success criterion and run rule
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 21
    checked = succ = runs2 = 0; viol = []
    for n in range(2, NMAX + 1):
        for e in product((0, 1), repeat=n):
            if not legal(e) or not any(e): continue
            R, h, _ = lift(e); W = orbit(R, e)
            prev = None
            for d in range(1, n):
                f = first_carry(W, e, d); checked += 1
                ok = f is not None and f[1] == -8
                if ok:
                    succ += 1; T = f[0] + 1
                    z = R % 8**(d + T)                 # R_{d+T}
                    o = orbit(z, e[:d+T])
                    crit = z < 8**d and all(x < 8**d for x in o[:T]) and o[T] >= 8**d
                    if not crit: viol.append(('crit', e, d))
                    if prev is not None:                 # previous width also succeeded: run of 2
                        runs2 += 1
                        if not z < 8**(d - 1): viol.append(('run', e, d))
                        if T - prev[0] - 1 not in (17, 18) and d >= 3: viol.append(('gap', e, d, T - prev[0] - 1))
                    # converse: criterion with z<8^(d-1) must imply previous width succeeded
                    if d >= 2 and z < 8**(d - 1) and prev is None: viol.append(('runconv', e, d))
                    prev = f
                else:
                    # converse of success criterion: no T with R_{d+T}<8^d crossing at T
                    for T in range(1, n - d + 1):
                        z = R % 8**(d + T)
                        if z < 8**d:
                            o = orbit(z, e[:d+T])
                            if all(x < 8**d for x in o[:T]) and o[T] >= 8**d: viol.append(('conv', e, d, T))
                    prev = None
    print('exhaustive n<=%d: windows %d, successes %d, adjacent success pairs %d, violations %d'
          % (NMAX, checked, succ, runs2, len(viol)), viol[:3])
