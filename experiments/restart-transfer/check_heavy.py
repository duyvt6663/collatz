"""Exact local checks for Heavy.md. The asymptotic results are proved on paper."""
from fractions import Fraction as Q
from itertools import combinations


def valuation(x, p):
    assert x
    i = 0
    while x % p == 0:
        x //= p
        i += 1
    return i


def step(x):
    if x % 2:
        return (3*x-1)//2, "A"
    if not x % 8:
        return 9*x//8, "B"
    raise ValueError("stopped")


def follow(x, word):
    for expected in word:
        x, a = step(x)
        assert a == expected
    return x


def candidates(K, y):
    assert K < y and y**5 <= K**8 and y % 18 == 9
    j = 0
    while K*9**j <= (y-1)*8**j:
        i = 0
        while K*9**j*3**i <= (y-1)*8**j*2**i:
            E, D = i+2*j, i+3*j
            x = (y*2**D+3**E-1)//3**E
            if x % 18 == 9:
                yield x, E, D
            i += 1
        j += 1


def special():
    K, y = 2**64, 71*3**60+18
    a_inputs = [x for x, e, d in candidates(K, y) if e == 60 and d % 6 == 0]
    assert len(a_inputs) >= 5
    entries = []
    for x in a_inputs:
        a = valuation(x-1, 2)
        assert x == 1+71*2**a
        z = follow(x, "A"*a+"B")
        assert z == 9*(1+71*3**a)//8
        entries.append((a, z))
    for (a, z), (b, w) in combinations(entries, 2):
        assert (a-b) % 6 == 0
        assert valuation(z-w, 2) == valuation(a-b, 2)-1

    K = 2**112
    t = 3**22*(2**78+1)
    y = ((t*3**114//2**120-9)//18)*18+9
    b_inputs = [(x, e) for x, e, d in candidates(K, y) if d == 120 and e <= 114]
    assert len(b_inputs) >= 20
    for x, e in b_inputs:
        assert x == 3**(114-e)*t
    for (x, e), (z, f) in combinations(b_inputs, 2):
        assert valuation(x-z, 2) == (1 if (e-f) % 2 else 2+valuation(e-f, 2))
    return len(entries), len(b_inputs)


def periodic(word):
    D0, E0, c = 0, 0, 0
    for a in word:
        if a == "A":
            c = 3*c+2**D0
            D0 += 1
            E0 += 1
        else:
            c *= 9
            D0 += 3
            E0 += 2
    gamma = Q(c, 3**E0-2**D0)
    P, den = gamma.numerator, gamma.denominator
    Emax, N = 52, 170
    mult = (-P*pow(3**Emax*2**N, -1, den)) % den
    num = P + 3**Emax*2**N*mult
    assert num % den == 0
    y, K = num//den, 2**161
    h = 132
    side = 1+h//4
    cells = {}
    cnt = 0
    for x, e, d in candidates(K, y):
        a = valuation(den*x-P, 2)
        if a < h:
            continue
        C = Q(3**e*(den*x-P), 2**d)
        q, r = divmod(a, D0)
        z = follow(x, word*q)
        assert z == gamma + Q(C, den)*Q(2)**(d-q*D0)*Q(3)**(q*E0-e)
        key = d//side, e//side
        cells.setdefault(key, []).append((x, C, q, r, z, q*E0-e))
        cnt += 1
    assert cnt > 1
    chains, separate = 0, 0
    for cell in cells.values():
        assert len({rec[1] for rec in cell}) == 1
        for (x, _, q, r, z, t), (xx, _, qq, rr, zz, tt) in combinations(cell, 2):
            if r != rr:
                continue
            if t == tt:
                assert z == zz
                if q < qq:
                    assert follow(xx, word*(qq-q)) == x
                else:
                    assert follow(x, word*(q-qq)) == xx
                chains += 1
            else:
                assert 2*abs(t-tt) <= h
                assert valuation(z-zz, 2) == r + valuation(3**abs(t-tt)-1, 2)
                separate += 1
    assert chains
    return cnt, chains, separate


if __name__ == "__main__":
    print("A and B tests:", *special())
    for word in ("AB", "AAB", "ABB", "AAAB", "ABAB"):
        print(word, "entries, coalescing pairs, separate pairs:", *periodic(word))
