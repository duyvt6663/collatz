"""Finite arithmetic in StrictCount.md and StrictSampling.md, with a small demo.

Only a replay. Python integers and fractions, the demo's small clocks and the
pseudorandom ranks do not implement the asymptotic complexity guarantee.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from math import comb, isqrt, prod
from random import Random


def step(y):
    return (3*y+1)//2 if y & 1 else y//2


def evaluate(y, t):
    """Return endpoint and chronological parity bits using two shorter words."""
    if t == 0:
        return y, b''
    if t == 1:
        return step(y), bytes([y & 1])
    z, low = divmod(y, 1 << t)
    first = t//2
    high, left = divmod(low, 1 << first)
    u, lword = evaluate(left, first)
    v, rword = evaluate(u+high*3**sum(lword), t-first)
    word = lword+rword
    return v+z*3**sum(word), word


def strict(word):
    k = 0
    for j, bit in enumerate(word, 1):
        k += bit
        if 10000*k <= 6309*j:
            return False
    return True


def classify(y, stop):
    """None on rejection, (s,i) on a strict hit, (-1,0) if still waiting."""
    assert stop >= 1
    if y <= 2 or y % 3 == 0:
        return None
    if y == 4:
        return 0, 0
    t = 1
    last = 0
    while True:
        z, word = evaluate(y, t)
        if z <= 2 or z == 4:
            # y>2 and y!=4. Within this interval the first time at
            # {1,2,4} is the first time at 4.
            lo, hi = last, t
            while hi-lo > 1:
                mid = (lo+hi)//2
                v = evaluate(y, mid)[0]
                if v <= 2 or v == 4:
                    hi = mid
                else:
                    lo = mid
            return (hi, sum(word[:hi])) if strict(word[:hi]) else None
        if not strict(word):
            return None
        if t == stop:
            return -1, 0
        last, t = t, min(2*t, stop)


def gap_mass(b, u):
    if b <= 0:
        return F(int(b == 0 and u == 0))
    return F(comb(u-1, b-1), 1 << u) if u >= b else F(0)


def ratio(n, d, a):
    """G_(n-d)(2n-a)/g_n, using the short falling factorials."""
    if d >= n:
        return gap_mass(n-d, 2*n-a)/gap_mass(n, 2*n)
    if a < d or a-d > n:
        return F(0)
    return F((1 << a)*prod(range(n-d, n))*prod(range(n-(a-d)+1, n+1)),
             prod(range(2*n-a, 2*n)))


def words(y, limit, depth=None, total=None):
    """Emit (gap count, total, last vertex) for the triangle m+t<=limit."""
    def visit(v, m, t):
        yield m, t, v
        if v % 3 and (depth is None or m < depth):
            end = limit-t-m if total is None else min(limit-t-m, total+1-t)
            for a in range(1, end):
                x, rem = divmod((v << a)-1, 3)
                if not rem and (6309*(t+a) >= 10000*(m+1) or x % 3 == 0):
                    yield from visit(x, m+1, t+a)
    yield from visit(y, 0, 0)


def signed(y, limit):
    """Exact truncated sources. Include the subtraction at newly raised totals."""
    e = defaultdict(F)
    for m, t, v in words(y, limit):
        mass = F(y, v)
        e[m, t] += mass
        for a in range(1, limit-t-m):
            e[m+1, t+a] -= mass/(1 << a)
    return {key: w for key, w in e.items() if w}


def layer(y, n, count, stop):
    """One inverse layer, formula (10). For small examples use count <= 4."""
    state = classify(y, stop)
    if state is None:
        return F(0), F(0)
    s, i = state
    w = F(min(n, s*s), n) if s >= 0 else F(1)
    q = F(0)
    for m, t, v in words(y, 11*count, depth=count, total=10*count):
        if m == count:
            r = ratio(n, i+m, s+t) if s >= 0 else F(0)
            q += F(y, v)*(1-r)
    return w, q


def scores(y, n, limit, stop):
    """The two unweighted scores w_y and q_y."""
    state = classify(y, stop)
    if state is None:
        return F(0), F(0)
    s, i = state
    w = F(min(n, s*s), n) if s >= 0 else F(1)
    q = F(0)
    for (l, t), e in signed(y, limit).items():
        r = ratio(n, i+l, s+t) if s >= 0 else F(0)
        q += e*(1-r)
    return w, q


def decode(word):
    """Invert the prescribed parity word, selecting the start in its octave."""
    low = 0
    state = 0
    power = 1
    for j, bit in enumerate(word):
        if state % 2 != bit:
            low += 1 << j
            state += power
        state = step(state)
        if bit:
            power *= 3
    return low + (1 << len(word))


class Octave:
    def __init__(self, bits):
        self.bits = bits
        self.dp = {}
        if bits <= 16:
            self.size = 1 << bits
            return
        for j in range(bits, -1, -1):
            for k in range(j+1):
                if j and 10000*k <= 6309*j:
                    w = 0
                elif j == bits:
                    w = 1
                else:
                    w = self.dp[j+1, k]+self.dp[j+1, k+1]
                self.dp[j, k] = w
        self.size = self.dp[0, 0]

    def get(self, rank):
        assert 0 <= rank < self.size
        if self.bits <= 16:
            return (1 << self.bits)+rank
        k = 0
        word = bytearray()
        for j in range(1, self.bits+1):
            left = self.dp[j, k]
            bit = int(rank >= left)
            rank -= bit*left
            word.append(bit)
            k += bit
        assert rank == 0
        return decode(word)


def sizes(n):
    """Full mathematical cutoffs. These can be very large."""
    h = (n-1).bit_length()
    b = 20*h
    length = isqrt(h-1)+1
    stop = max((isqrt(n-1)+1)*(1+h), 50000*(b+135*65536))
    return b, length, stop


def draws(b, size, j, mult):
    return size if b <= j else 1+((mult << j)*size-1)//(1 << b)


def stage(n, bits, length, stop, j, mult, rng, entry=scores):
    """One sampling stage, rounded per payment. A demo can shorten all cutoffs."""
    assert bits > 2 and n >= 2 and j >= 0 and mult >= 1
    scale = 1 << (20*(1+(n-1).bit_length()))
    sw = round(F(scale, n))
    sq = round(entry(4, n, length, stop)[1]*scale/4)
    used = 1
    for b in range(bits):
        group = Octave(b)
        r = draws(b, group.size, j, mult)
        used += r
        for k in range(r):
            rank = k if b <= j else rng.randrange(group.size)
            y = group.get(rank)
            if y == 4:
                continue
            w, q = entry(y, n, length, stop)
            sw += round(w*group.size*scale/(r*y))
            sq += round(q*group.size*scale/(r*y))
    return F(sw, scale), F(sq, scale), used


def estimate(n, bits, length, stop, mult, rng, entry=scores):
    """Run doubling stages. The proof uses sizes(n) and a growing multiplier."""
    used = 0
    last = (n-1).bit_length()
    for j in range(last+1):
        sw, sq, count = stage(n, bits, length, stop, j, mult, rng, entry)
        used += count
        if sw*(2 << j) >= 1 or j == last:
            return sw, sq, used, j


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--n', type=int, default=64)
    parser.add_argument('--bits', type=int, default=20)
    parser.add_argument('--length', type=int, default=18)
    parser.add_argument('--stop', type=int, default=256)
    parser.add_argument('--mult', type=int, default=2)
    parser.add_argument('--seed', type=int, default=5677)
    a = parser.parse_args()
    if a.n < 2 or a.bits < 3 or min(a.stop, a.mult, a.length) < 1:
        parser.error('Need n>=2, bits>=3 and positive stop, mult, length')
    sw, sq, used, j = estimate(a.n, a.bits, a.length, a.stop, a.mult, Random(a.seed))
    print('Finite replay only. No bound on the limiting success density.')
    print('n, bits, source cutoff, deadline, multiplier:', a.n, a.bits, a.length, a.stop, a.mult)
    print('positive and signed estimates:', float(sw), float(sq))
    print('draws including deterministic entries, final scale:', used, 1 << j)


if __name__ == '__main__':
    main()
