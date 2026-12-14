"""Finite attacks on W47 and W48. All arithmetic, including thresholds, is exact."""
from itertools import combinations, product
from fractions import Fraction
from growth import RULES, step


def divisibility():
    # r=2, c=(1,-1), epsilon=1/4. Solve for u modulo 2**M.
    for p in (3, 5):
        for m in (4, 8, 12, 16, 20):
            mod = 1 << m
            xs = [p**t << s for t in range(m+1) for s in range(m+1)]
            hits = 0
            best = None
            for a in range(m+1):
                scale = p**a
                inv = pow(scale, -1, mod)
                for v in xs:
                    for w in xs:
                        u = (w-v)*inv % mod
                        if not 1 <= u <= 1 << (3*m//4):
                            continue
                        lead = scale*u
                        if m*max(v, w) > lead:
                            continue
                        assert (lead+v-w) % mod == 0
                        hits += 1
                        best = min(best or (u,a,v,w), (u,a,v,w))
            print('div', p, m, hits, best)


def sparse():
    # Minimize z0 over *all* signed correction lists with support <=2.
    for q, unit in ((9, 1), (25, 17)):
        for m in (4, 8, 16, 32, 64):
            mod = 8**m
            weights = [-unit*8**i*pow(q, -1-i, mod) for i in range(m)]
            best = mod
            for r in range(3):
                for pos in combinations(range(m), r):
                    for signs in product((-1, 1), repeat=r):
                        z = sum(weights[i]*s for i,s in zip(pos, signs)) % mod or mod
                        best = min(best, z)
                        corrections = dict(zip(pos, signs))
                        for i in range(m):
                            z, rem = divmod(q*z + unit*corrections.get(i, 0), 8)
                            assert z > 0 and not rem
            print('sparse', q, m, best, 'below_or_equal', best**4 <= mod**3)


def triples(x, p, sign):
    bits = []
    for _ in range(3):
        bits.append(x & 1)
        x = step(x, p, sign)
    return {(1,1,0): 0, (1,0,1): 1}.get(tuple(bits)) if x & 1 else None, x


def rounded():
    for p, sign in RULES:
        for x in range(1, 1 << 16, 2):
            digit, end = triples(x, p, sign)
            z = (x-1)//2
            q = p*p
            c = (q+sign*(p+2)-8)//2
            d = (-sign*(q*z+c)) % 8
            assert (digit is not None) == (d <= 1)
            if digit is not None:
                assert d == digit and 8*((end-1)//2) == q*z+c+sign*d
            if p == 3:
                y = (x+5*sign)//2
                if sign == 1 and y > 6:
                    f = lambda a: (9*a+7)//8
                    assert f(y)-f(y-6) == 6+(d > 1)
                if sign == -1 and y > 0:
                    f = lambda a: 9*a//8
                    assert f(y+6)-f(y) == 6+(d > 1)
                    assert f(y)-7 == (9*(y-7)+7)//8
            else:
                y = 17*z + 12
                if digit is not None:
                    assert 8*((17*end+7)//2) == 25*y+17*d
                assert (25*(z+1)+19)//8 - (25*z+19)//8 >= 3
        print('triples', p, sign, 1 << 15)

    # Exhaust 12-bit words, verify the W47 transforms on overlapping windows.
    n, m = 12, 4
    for q, unit in ((9, 1), (25, 17)):
        mod = 8**n
        seen = set()
        comparisons = 0
        for bits in product((0, 1), repeat=n):
            # Work in the translated coordinate z=(x-1)/2 for + rules.
            c = 3 if q == 9 else 12
            z = -sum((d+c)*8**i*pow(q, -1-i, mod) for i,d in enumerate(bits)) % mod
            assert z not in seen
            seen.add(z)
            y = [unit*z+(3 if q == 9 else 12)]
            for d in bits:
                nxt, rem = divmod(q*y[-1]+unit*d, 8)
                assert not rem and nxt > y[-1]
                y.append(nxt)
            for i,j in combinations(range(n-m+1), 2):
                comparisons += 1
                for t in range(m):
                    a, b = i+t, j+t
                    def error(u, v):
                        return 8*v-q*u
                    diff = error(y[b]-y[a], y[b+1]-y[a+1])
                    agree = error(y[b]+y[a]+1, y[b+1]+y[a+1]+1)
                    assert diff == unit*(bits[b]-bits[a])
                    assert agree == unit*(bits[b]+bits[a]-1)
                    assert error(y[a]+1, y[a+1]+1) == unit*(bits[a]-1)
        print('windows', q, len(seen), comparisons)
    y = 4152473656814142149205822564919416
    x, lo = 2*y-5, y-6
    for i in range(1,58):
        digit, x = triples(x, 3, 1)
        y, lo = (9*y+7)//8, (9*lo+7)//8
        assert y-lo == 6+(i == 57)
        assert (digit is None) == (i == 57)
        if i <= 56:
            assert x == 2*y-5
    print('W49 witness OK')


def split(bits, b):
    # Cut even if the earlier partner lies in another piece.
    cuts = [0]+[i for i in range(b,len(bits)) if bits[i] != bits[i-b]]+[len(bits)]
    for start, stop in zip(cuts, cuts[1:]):
        mid = stop - (stop-start) % b
        if mid > start:
            yield start, mid, b
        if mid < stop:
            yield mid, stop, stop-mid


def boundaries():
    n = 13
    for p, sign in RULES:
        count = singular = pieces = 0
        seen = set()
        for x in range(1, 2**n+1):
            values = [x]
            for _ in range(n):
                values.append(step(values[-1], p, sign))
            bits = tuple(v & 1 for v in values[:-1])
            seen.add(bits)
            weights = [p**sum(bits[i:]) << i for i in range(n+1)]
            for b in range(1, 7):
                cuts = list(split(bits, b))
                assert len(cuts) <= 2*(1+sum(i != j for i,j in zip(bits,bits[b:])))
                total = weights[0]*x
                for l,r,h in cuts:
                    pieces += 1
                    word = bits[l:l+h]
                    assert bits[l:r] == word*((r-l)//h)
                    # Obtain C from actual one-block endpoints.
                    num = (values[l+h] << h) - p**sum(word)*values[l]
                    den = p**sum(word)-(1 << h)
                    a, d = values[l], values[r]
                    assert weights[l]*(den*a+num) == weights[r]*(den*d+num)
                    term, rem = divmod(num*(weights[l]-weights[r]), den)
                    assert not rem
                    total += term
                    if den*d+num == 0:
                        singular += 1
                        assert den*a+num == 0
                    else:
                        ratio = Fraction(weights[r]*d, weights[l]*a)
                        assert ratio == Fraction(d*(den*a+num), a*(den*d+num))
                assert total == values[-1] << n
                count += 1
        assert len(seen) == 2**n
        print('boundaries', p, sign, count, pieces, singular)


def finite_exceptions():
    # For each start, test the first m >= 5/4 log_2 x (m>=1).
    # Longer runs only increase D and decrease the minimum.
    for p, sign in RULES:
        best = (0,)
        hits = 0
        for x in range(2, 2**16+1):
            m = ((x**5-1).bit_length()+3)//4
            assert 2**(4*m-4) < x**5 <= 2**(4*m)
            values = [x]
            for _ in range(m):
                values.append(step(values[-1], p, sign))
            bits = [v & 1 for v in values[:-1]]
            if sum(a != b for a,b in zip(bits,bits[1:])) <= 2:
                best = max(best, (min(values), x, m))
                hits += 1
        print('finite', p, sign, hits, best)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    divisibility()
    sparse()
    rounded()
    boundaries()
    finite_exceptions()
