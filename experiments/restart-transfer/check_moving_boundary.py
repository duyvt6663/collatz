"""Exact finite tests of the first loss and the extra-gap comparison."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb


def critical(j):
    return Q(comb(2*j-2, j-1), j*2**(2*j-1))


def grid():
    checks = delayed = edges = 0
    for gaps in product(range(1, 5), repeat=7):
        xs = [0]
        for g in gaps:
            xs.append(xs[-1]+g-2)
        i = next((j for j, x in enumerate(xs) if x < 0), None)
        if i is None:
            continue
        assert xs[i] == -1
        for a, b in ((1, 2), (1, 3), (1, 6), (1, 17), (2, 7), (3, 11)):
            f = next((j for j, x in enumerate(xs) if b*x+a*j < 0), None)
            if i*a < b:
                assert f == i
            for L in range(len(xs)-i):
                m = a*(i+L)//b
                if min(xs[i:i+L+1]) <= -1-m:
                    assert f is not None and f <= i+L
            if f is None:
                continue
            assert f >= i
            assert b*(1+xs[f])+a*f == (a*f) % b
            if a*i//b == a*f//b:
                assert (a*i) % b+a*(f-i) == (a*f) % b
            else:
                assert a*i < b*(a*i//b+1) <= a*f
            delayed += f > i
            edges += (a*i) % b == 0
            checks += 1
    assert min(delayed, edges) > 0
    print("moving failures", checks, "delayed", delayed, "integer edges", edges)


def residue(word):
    value, mod = 0, 1
    for g in reversed(word):
        mod *= 3
        value = (3*value+1)*pow(2**g, -1, mod) % mod
    return value


def read(word, value):
    for g in word:
        value = (value << g)-1
        if value % 3:
            return None
        value //= 3
    return value


def lost(n, x=0, prefix=()):
    # End for the first time at -1 after n gaps.
    if n == 1:
        if not x:
            yield prefix+(1,)
        return
    for g in range(1, n+1-x):
        if x+g >= 2:
            yield from lost(n-1, x+g-2, prefix+(g,))


def extensions():
    checks = 0
    for i in (5, 7, 9):
        paths = list(lost(i))
        assert Q(len(paths), 2**(2*i-1)) == critical(i)
        l = (i-3)//2
        exts = list(product(range(1, 5), repeat=l))
        for w in paths:
            y0 = residue(w)
            images = {read(w, y0+3**i*j) % 3**l: j for j in range(3**l)}
            assert len(images) == 3**l
            for v in exts:
                assert 3*(sum(w)+l) >= 5*(i+l)
                j = images[residue(v)]
                assert residue(w+v) == y0+3**i*j
                assert read(w+v, y0+3**i*j) is not None
                checks += 1
    print("critical words with marked continuations", checks)


def poly_mul(p, q):
    result = Counter()
    for i, x in p.items():
        for j, y in q.items():
            result[i+j] += x*y
    return {i: v for i, v in result.items() if v}


def poly_pow(p, n):
    m = {0: 1}
    for _ in range(n):
        m = poly_mul(m, p)
    return m


def divisible(p, q):
    work = Counter(p)
    while work and max(work) >= max(q):
        i = max(work)
        assert q[max(q)] in (-1, 1)
        coeff = work[i]*q[max(q)]
        for j, y in q.items():
            work[i-max(q)+j] -= coeff*y
        work = Counter({j: v for j, v in work.items() if v})
    return not work


def exponential():
    # z=exp(-lambda/b) obeys z^(b-a)*(2-z^b)=1.
    # Clear denominators for the average over an entire extra block.
    checks = 0
    for a, b in ((1, 2), (1, 7), (2, 9), (3, 11), (4, 13)):
        one = {b-a: 2, 2*b-a: -1}
        law = {**one, 0: -1}
        for L in range(1, 10):
            # Negative binomial counts for the total of L fair gaps.
            coeff = poly_pow({0: 2, b: -1}, L)
            for h in range(18):
                total = sum(v*Q(comb(L+h-j//b-1, L-1), 2**(L+h-j//b))
                            for j, v in coeff.items() if j <= b*h)
                assert total == (h == 0)
            for r in range(b):
                num = Counter(poly_mul({r: 1}, poly_pow(one, L)))
                num[r] -= 1
                assert divisible(num, law)
                checks += 1
    print("exact exponential cancellations over the extra block", checks)


def delay_check():
    # W_m is the sum of m critical times. Check the prefix probabilities
    # against a direct walk of independent gaps, stopping after 17 gaps.
    stop = 17
    law = {j: critical(j) for j in range(1, stop+1)}
    dist = {0: Q(1)}
    for m in range(1, 9):
        dist = {j: sum(dist.get(j-i, 0)*law[i] for i in range(1, j+1))
                for j in range(1, stop+1)}
        live = {m: Q(1)}
        for j in range(1, stop+1):
            nxt = Counter()
            for x, p in live.items():
                # States above stop-j cannot hit by the deadline.
                for g in range(1, stop-j+3-x):
                    nxt[x+g-2] += p*Q(1, 2**g)
            assert nxt.pop(0, 0) == dist[j]
            live = nxt
    print("critical convolution vs direct first loss", 8*stop)


if __name__ == "__main__":
    grid()
    extensions()
    exponential()
    delay_check()
