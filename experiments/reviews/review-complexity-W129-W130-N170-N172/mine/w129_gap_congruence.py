"""Independent replay of W129's algebra on actual orbits, for 3n+1 and the 3n-1 mirror.

For every seed x <= N, block length m <= MMAX and gaps g0, g1, g2 <= GMAX we read four length-m
parity words separated by the gaps.  Each time word 2 copies word i and word 3 copies word h
(i, h in {0,1}) we verify with exact integers:
  (a) Y2 = Yi + 3^a k with k = (X2 - Xi)/2^m             (copy identity)
  (b) 2^g X_{j+1} = 3^b Y_j + D_j, 0 <= s*D_j <= 3^g - 2^g  (gap form; s = sign of the map)
  (c) 2^m divides S = Delta + 3^(a+b_i+b_2) k             (W129's congruence and Delta formula)
  (d) |Delta| <= 4 * 3^G * max(X0, X1)
  (e) if X0, X1 < 2^m and the four states are distinct: W0 != W1 and k >= 1
Each verified (seed, m, gaps, i, h) instance counts as one comparison.
The doc's table example (seed 759, m = 4) is checked first.
"""
def step(x, s):
    return (3*x + s) >> 1 if x & 1 else x >> 1

def orbit(x, n, s):
    o = [x]
    for _ in range(n):
        o.append(step(o[-1], s))
    return o

def affine(states, s):
    """odd count b and constant D with 2^len * last = 3^b * first + D, built bit by bit."""
    b, D = 0, 0
    for t, y in enumerate(states):
        if y & 1:
            D = 3*D + s * (1 << t)
            b += 1
    return b, D

def run(N, MMAX, GMAX, s):
    comps = small = 0
    for x in range(1, N + 1):
        P = orbit(x, 4*MMAX + 3*GMAX, s)
        for m in range(1, MMAX + 1):
            for g0 in range(GMAX + 1):
                for g1 in range(GMAX + 1):
                    for g2 in range(GMAX + 1):
                        g = (g0, g1, g2)
                        st = [0, m + g0, 2*m + g0 + g1, 3*m + g0 + g1 + g2]
                        X = [P[t] for t in st]
                        W = [tuple(P[t + j] & 1 for j in range(m)) for t in st]
                        if len(set(W)) > 2:
                            continue
                        Y = [P[t + m] for t in st[:3]]
                        a_ = [affine(P[t:t + m], s)[0] for t in st[:3]]
                        bD = [affine(P[st[j] + m: st[j] + m + g[j]], s) for j in range(3)]
                        for j in range(3):
                            bj, Dj = bD[j]
                            assert (1 << g[j]) * X[j + 1] == 3**bj * Y[j] + Dj
                            assert 0 <= s * Dj <= 3**g[j] - 2**g[j]
                        for i in (0, 1):
                            if W[2] != W[i]:
                                continue
                            for h in (0, 1):
                                if W[3] != W[h]:
                                    continue
                                a = a_[i]
                                k, rem = divmod(X[2] - X[i], 1 << m)
                                assert rem == 0 and Y[2] == Y[i] + 3**a * k
                                (bi, Di), (b2, D2) = bD[i], bD[2]
                                Delta = 3**b2 * ((1 << g[i]) * X[1] - Di) + 3**bi * D2 - (1 << g[2]) * 3**bi * X[h]
                                S = Delta + 3**(a + bi + b2) * k
                                assert S % (1 << m) == 0, (s, x, m, g, i, h)
                                assert abs(Delta) <= 4 * 3**sum(g) * max(X[0], X[1])
                                comps += 1
                                if X[0] < (1 << m) and X[1] < (1 << m) and len(set(X)) == 4:
                                    assert W[0] != W[1] and k >= 1
                                    small += 1
    return comps, small

def single_copies(N, MMAX, GMAX, s):
    """Exercise step (e) where it bites: three blocks, word 2 copies word i, X0, X1 < 2^m, distinct."""
    n = 0
    for x in range(1, N + 1):
        P = orbit(x, 3*MMAX + 2*GMAX, s)
        for m in range(1, MMAX + 1):
            for g0 in range(GMAX + 1):
                for g1 in range(GMAX + 1):
                    st = [0, m + g0, 2*m + g0 + g1]
                    X = [P[t] for t in st]
                    if not (X[0] < (1 << m) and X[1] < (1 << m) and len(set(X)) == 3):
                        continue
                    W = [tuple(P[t + j] & 1 for j in range(m)) for t in st]
                    assert W[0] != W[1]
                    for i in (0, 1):
                        if W[2] == W[i]:
                            k, rem = divmod(X[2] - X[i], 1 << m)
                            assert rem == 0 and k >= 1
                            n += 1
    return n

if __name__ == "__main__":
    P = orbit(759, 16, 1)
    X = [P[0], P[4], P[8], P[12]]
    W = [tuple(P[t + j] & 1 for j in range(4)) for t in (0, 4, 8, 12)]
    assert X == [759, 1282, 722, 407] and W[0] == W[3] and W[1] == W[2] and W[0] != W[1]
    k = (X[2] - X[1]) // 16; a = sum(W[1]); Delta = X[1] - X[0]
    assert (k, Delta, a, Delta + 3**a * k) == (-35, 523, 2, 208) and 208 % 16 == 0
    print("table example: words 1110 0101 0101 1110, k=-35, Delta=523, a=2, S=208=13*16  OK")
    total = 0
    for s, N, MMAX, GMAX in [(1, 2000, 6, 3), (-1, 2000, 6, 3), (1, 300, 10, 4), (-1, 300, 10, 4)]:
        c, sm = run(N, MMAX, GMAX, s)
        total += c
        print(f"map 3n{'+' if s > 0 else '-'}1: seeds<={N}, m<={MMAX}, gaps<={GMAX}: {c} comparisons, "
              f"{sm} with X0,X1<2^m and distinct states; all identities hold")
    print("total comparisons:", total)
    for s in (1, -1):
        print(f"map 3n{'+' if s > 0 else '-'}1: {single_copies(20000, 14, 3, s)} single copies with X0,X1<2^m and "
              f"distinct states (seeds<=20000, m<=14, gaps<=3); W0 != W1 and k >= 1 in every one")
