"""Check the finite partition, modified last gap, and first-hit accounting."""
from fractions import Fraction
from itertools import accumulate, product


def scores(word, c, e):
    return list(accumulate((e-c*a for a in word), initial=0))


def partition():
    count = 0
    for c, e in ((3, 5), (5, 8)):
        for full in product(range(1, 6), repeat=6):
            s = scores(full, c, e)
            pivots = []
            for k in range(len(s)):
                if all(s[k] > x for x in s[:k]) and all(s[k] >= x for x in s[k+1:]):
                    pivots.append(k)
            assert pivots == [s.index(max(s))]
            k, = pivots
            assert not k or full[k-1] == 1
            assert not k or sum(full[:k])*c < k*e
            count += 1
    return count


def positive_parts(k, limit):
    if not k:
        yield ()
        return
    for a in range(1, limit-k+2):
        for tail in positive_parts(k-1, limit-a):
            yield (a,)+tail


def walk(v, p):
    for a in p:
        y = (v << a)-1
        if y % 3:
            return None
        v = y//3
    return v


def legal_residue(word):
    v, d = 0, 1
    for a in reversed(word):
        d *= 3
        v = (3*v+1)*pow(2**a, -1, d) % d
    return v


def modified():
    count = multiples = 0
    for c, e in ((3, 5), (5, 8), (6309, 10000)):
        for k in range(1, 9):
            for word in positive_parts(k, (e*k-1)//c):
                s = scores(word, c, e)
                if s[-1] <= max(s[:-1]):
                    continue
                assert word[-1] == 1
                for i in range(3):
                    v = legal_residue(word)+i*3**k
                    u = walk(v, word)
                    assert u is not None and u > 0
                    multiples += u % 3 == 0
                    z = walk(v, word[:-1])
                    assert z % 3
                    allowed = [b for b in range(4, 10) if (2**b*z) % 9 in (4, 7)]
                    assert len(allowed) == 2
                    for b in allowed:
                        assert walk(v, word[:-1]+(b,)) % 3
                        assert c*b >= 2*e-c
                        for tail in ((), (2,), (4, 1, 1), (3, 2, 1, 3), (5, 1, 2, 1, 2)):
                            assert max(scores(tail, c, e)) == 0
                            new = word[:-1]+(b,)+tail
                            t = scores(new, c, e)
                            cuts = [l for l, y in enumerate(t)
                                    if all(y+(e-c) > a for a in t[:l])
                                    and all(y-(e-c) >= a for a in t[l+1:])]
                            assert cuts == [k-1]
                            assert new[:k-1]+(1,) == word
                            count += 1
    assert multiples > 0
    return count, multiples


def step(x, sign):
    return (3*x+sign)//2 if x % 2 else x//2


def hits(x, sign, limit=None):
    table, w = {}, Fraction(1)
    while x not in table and (limit is None or len(table) < limit):
        table[x] = w
        if x % 2:
            w *= Fraction(3*x, 3*x+sign)
        x = step(x, sign)
        assert len(table) < 10000
    return table, x, w


def marks(sign):
    # For the cycle test on the minus map, use a [0,1] mark on odds too.
    comparisons = overlap = 0
    for x in range(1, 257):
        all_hits = hits(x, sign)[0]
        for n in (0, 1, 6, 21, 87):
            pre, y, w = hits(x, sign, n)
            post = hits(y, sign)[0]
            assert set(all_hits) == set(pre) | set(post)
            for v in all_hits:
                for a in (0, sign, 2*sign):
                    whole = all_hits[v]**a
                    extra = (w*post[v])**a if v in post else 0
                    early = pre[v]**a if v in pre else 0
                    assert 0 <= whole-extra <= early <= 1
                    assert (whole == extra) if v not in pre else (whole == early)
                    comparisons += 1
                    overlap += v in pre and v in post
    assert overlap
    return comparisons, overlap


if __name__ == "__main__":
    print("partitions", partition())
    print("replacement tests, nonunit starts", modified())
    for sign in (1, -1):
        print("marked hits, repeated", sign, marks(sign))
