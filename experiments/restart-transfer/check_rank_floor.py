"""Deterministic part of RankFloor. No distributional assertions."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt


def observe(x, K):
    target = 1 << (K-isqrt(isqrt(K)))
    odd, rank = 0, 5*K+1
    a = x
    tau, m, time = 5*K+1, x, 0
    for j in range(5*K+1):
        if x <= 2 and j < tau:
            tau = j
        if x < m and j*50 <= 243*K:
            m, time = x, j
        if rank > 5*K and (1 << j) >= target:
            rank = j
        if j == 5*K:
            break
        if x % 2:
            x = (3*x+1)//2
            odd += 1
            target *= 3
        else:
            x //= 2
    assert target == (1 << (K-isqrt(isqrt(K))))*3**odd
    bit = 100*odd > 251*K
    late = tau*25 > 122*K
    y = m
    for _ in range(K//50):
        y = (3*y+1)//2 if y % 2 else y//2
    assert time+K//50 <= (122*K)//25
    # Since {1,2} is closed, the test at the final date suffices.
    assert (y > 2) == (tau > time+K//50)
    assert not late or y > 2
    if K >= 600:
        assert not bit or late
    return rank, a, bit, m, y > 2, late


def block(starts, K, stats):
    rows = sorted(observe(a,K) for a in starts)
    n = len(rows)
    assert n % 4 == 0
    stats['starts'] += n
    stats['small early ones'] += sum(bit and not late for _,_,bit,_,_,late in rows)
    for cutoff in (2, 4, 16, 1 << (K//2)):
        high = sum(m >= cutoff for _,_,_,m,_,_ in rows)
        low = sum(m < cutoff and delayed for _,_,_,m,delayed,_ in rows)
        stats['high terms'] += high
        stats['low terms'] += low
        for i in (2,5):
            errors = sum(z[i] != (4*j >= 3*n) for j,z in enumerate(rows))
            ones = sum(z[i] for z in rows)
            assert n//4 <= ones + errors
            if i == 5 or K >= 600:
                assert ones <= high+low
                if 20*errors <= n:
                    assert n <= 5*(high+low)
    stats['blocks'] += 1


def main():
    assert 2**84 < 3**53
    alpha = F(84,53)
    assert 600*(1+alpha/100-F('4.88')*(1-alpha/2)) > 1+alpha/2
    small, large = Counter(), Counter()
    for K in range(4,15):
        size = 1 << (K-K//2)
        for l in range(1 << K, 2 << K, size):
            block(range(l,l+size),K,small)
    for K in (600,601,623,640,701,811):
        n = 1 << K
        for left in (n, 5*n//4, 2*n-32):
            block(range(left,left+32),K,large)
        block([n+((i**3+1)*n//(32**3)) for i in range(32)],K,large)
    assert small['high terms'] and small['low terms'] and small['small early ones']
    assert not large['small early ones']
    print('whole small octaves with small-width exceptions', dict(small))
    print('selected lists in the proven range', dict(large))


if __name__ == "__main__":
    main()
