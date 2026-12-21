"""Exact finite enumerations and test packets for Stability.md (Python 3.9+)."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, lcm

rows = {"A": (2, 3, 1), "B": (8, 9, 0)}
pairs = list(product(range(5), repeat=2))


def local_counts():
    for row, (w, f, _) in rows.items():
        values = [w*a+f*b for a, b in pairs]
        assert max(Counter(values).values()) == (2 if row == "A" else 1)
        possible = [q for q in range(1, 69)
                    if max(Counter(t % q for t in values).values()) >= 4]
        assert possible == list(range(1, 10))+([12, 17] if row == "B" else [])
    for a in (1, 3, 9):
        for b in (1, 2, 4, 8):
            if a*b > 12:
                assert ceil(5/a)*ceil(5/b) <= 3
    four = Counter((a-b+c-d) % 17 for (a, b), (c, d) in product(pairs, repeat=2))
    assert max(four.values()) == 85 and 7*85 < 5**4
    weights = [2**j*3**(6-j) for j in range(7)]
    low = sum(8*sum(x*y for x, y in zip(c, weights)) < 27*3**6
              for c in product(range(5), repeat=7))
    assert low == 9766 and 7*low < 5**7
    assert 9**31 >= 32*8**31


def sevens():
    # Cover all sign patterns through 12 digits; reuse shared prefixes.
    def extend(ways, k, depth):
        nxt = [sum(ways[(j-k*c) % 7] for c in range(5)) for j in range(7)]
        assert max(nxt)-min(nxt) == 1 and 7*(nxt[0]-1) < 5**depth
        if depth < 12:
            extend(nxt, 2*k % 7, depth+1)
            extend(nxt, -2*k % 7, depth+1)
    extend([1]+[0]*6, 1, 1)


def check(word, y, T, r, expect):
    # These examples choose H so that every nonzero, zero-phase choice passes.
    n = len(word)
    H = ceil(4*sum(y))
    Q = 4*T
    assert T > (15*(n+1)+54)*H and len(y) == n+1 == len(r)
    phases = [((a-b)/Q) % 1 for a, b in zip(r, y)]
    p = lcm(*(x.denominator for x in phases))
    assert p*H < Q
    ways = [1]+[0]*(p-1)
    for x in phases:
        ways = [sum(ways[(j-c*int(p*x)) % p] for c in range(5)) for j in range(p)]
    assert sum(ways) == 5**(n+1)
    hits = ways[0]-1
    assert (7*hits > 5**(n+1)) == expect
    if p == 7:
        assert max(ways)-min(ways) == 1
    if p in (5, 8, 9):
        assert hits == 5**n-1
    # Possible pairs (phase residue, integer slope mod 30). An empty
    # vector has slope zero and cannot supply a coprime witness.
    total_width = 1
    for row in word:
        total_width *= rows[row][0]
    mult, width = 1, 1
    support = {(0, 0)}
    for i, phase in enumerate(phases):
        slope = mult*(total_width//width)
        support = {((a+c*int(p*phase)) % p, (b+c*slope) % 30)
                   for a, b in support for c in range(5)}
        if i < n:
            w, f, _ = rows[word[i]]
            mult *= f
            width *= w
    if p == 5:
        assert all(b % 5 == 0 for a, b in support if a == 0)
    if expect:
        assert any(a == 0 and gcd(b, 30) == 1 for a, b in support) == (p == 1)
    for i, row in enumerate(word):
        w, f, delta = rows[row]
        assert f*y[i] == w*y[i+1]+delta
        assert (f*r[i]-w*r[i+1]-delta) % Q == 0
        if not expect:
            continue
        # Recover from the low two-site scores, including the zero pair.
        local = [(a, b, (a*r[i]+b*r[i+1]) % Q) for a, b in pairs
                 if (a*r[i]+b*r[i+1]) % Q <= H]
        assert len(local) >= 4
        orders = []
        for a, b, s in local:
            D = w*a+f*b
            if not D:
                continue
            orders.append(D)
            assert F(w*s+delta*b, D) == y[i]
            assert F(f*s-delta*a, D) == y[i+1]
        assert all(gcd(*orders) % t.denominator == 0 for t in phases[i:i+2])


def examples(n):
    # Integral all-B, genuine fifths, sevenths, and alternating order 17.
    word = "B"*n
    base = [8**(n-i)*9**i for i in range(n+1)]
    for d in (1, 5, 7, 17):
        y = [F(a, d) for a in base]
        T = d*(15*(n+1)+54)*ceil(4*sum(y))+1
        r = [a*pow(d, -1, 4*T) % (4*T) for a in base]
        check(word, y, T, r, d in (1, 5))
    # Same order-five phases but integral lifts when 5 divides T.
    y = list(map(F, base))
    T = 5*((15*(n+1)+54)*ceil(4*sum(y))+1)
    r = [a+(4*T//5)*pow(3, i, 5) for i, a in enumerate(base)]
    check(word, y, T, r, True)
    # A half-integer terminal output, the initial n-1 rows are ordinary.
    y = [F(a, 2) for a in base]
    T = 2*(15*(n+1)+54)*ceil(4*sum(y))+1
    r = [a//2 for a in base[:-1]]+[(base[-1]+T)//2]
    check(word, y, T, r, True)
    # Denominator nine at the first site, with fixed or nontrivial tail.
    word = "B"+"A"*(n-1)
    for s in (0, 2**(n-1) if n % 2 else 2**n):
        y = [F(8*(1+s), 9)]+[1+s*F(3, 2)**j for j in range(n)]
        T = 9*(15*(n+1)+54)*ceil(4*sum(y))+1
        r = [8*(1+s)*pow(9, -1, 4*T) % (4*T)]+list(map(int, y[1:]))
        check(word, y, T, r, True)


if __name__ == "__main__":
    local_counts()
    sevens()
    for length in (32, 33, 104):
        examples(length)
    print("Pair denominators, 4095 order-seven patterns, 17-phase count, 9766 low terminal tuples and 24 packets with slope checks passed")
