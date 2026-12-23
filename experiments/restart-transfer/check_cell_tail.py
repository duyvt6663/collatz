"""Exact finite checks on stopped gaps and two consecutive binomial smoothings."""
from collections import Counter
from math import comb


def step(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def stopped(a, n):
    b = 3*a+2
    g = 1
    for _ in range(n):
        g += (b % 2)-(a % 2)
        if g == 0:
            break
        a, b = step(a), step(b)
    return g


def stopped_words():
    # At each node the two children either repeat its stopped gap or
    # move it symmetrically by one. Test the supermartingale at exp(t)=2.
    count = 0
    for n in range(14):
        for a in range(2**n):
            g = stopped(a, n)
            b, c = sorted(stopped(x, n+1) for x in (a, a+2**n))
            assert b == g == c or (g > 0 and (b, c) == (g-1, g+1))
            f = lambda x: (2**(15+x)-2**(15-x))
            assert 2*(f(b)+f(c)) <= 5*f(g)
            count += 1
    return count


def smoothing():
    # Discrete version with a fair binomial kernel. Test inversion by
    # a triangular solve and the exact optimum over all binary fields.
    count = 0
    for m in range(1, 8):
        weights = [comb(m, j) for j in range(m+1)]
        for r in range(1, 7):
            combined = Counter()
            for i, w in enumerate(weights):
                for j in range(r+1):
                    combined[i+j] += w*comb(r, j)
            recovered = []
            for i in range(m+1):
                recovered.append(combined[i]-sum(comb(r, j)*recovered[i-j]
                                                  for j in range(1, min(i, r)+1)))
            assert recovered == weights
            assert combined == Counter({k: comb(r+m, k) for k in range(r+m+1)})
        for gap in (1, 2, 3):
            diffs = [comb(m, i-gap) if i >= gap else 0 for i in range(m+1+gap)]
            for i, w in enumerate(weights):
                diffs[i] -= w
            optimum = sum(d for i, d in enumerate(diffs) if 2*i > m+gap)
            assert optimum == sum(abs(d) for d in diffs)//2
            for mask in range(2**len(diffs)):
                signed = sum(d for i, d in enumerate(diffs) if (mask >> i) & 1)
                assert abs(signed) <= optimum
                count += 1
    return count


if __name__ == "__main__":
    print(f"Verified {stopped_words()} stopped prefixes and {smoothing()} binary fields.")
