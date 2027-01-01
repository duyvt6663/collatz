"""Finite checks of two paired stops. No permanent labels are inferred."""

from collections import Counter, defaultdict
from fractions import Fraction


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def word(x, n):
    w = 0
    for i in range(n):
        w |= (x & 1) << i
        x = step(x)
    return w


def xor_check():
    tests = 0
    for p in range(2, 11):
        m = 1 << p
        for base in (1, (1 << 82) + 103):
            words = [(word(x, p), word(3*x, p)) for x in range(base, base+m)]
            for a in range(p):
                for b in range(p):
                    if a == b:
                        continue
                    n = p-max(a, b)
                    hist = Counter(((x >> a) ^ (y >> b)) % (1 << n) for x, y in words)
                    assert len(hist) == 1 << n
                    assert set(hist.values()) == {m >> n}
                    tests += 1
    print("unequal-date uniform histograms", tests)


def merger_check():
    for k in range(512):
        x = 4*k+3
        assert (step(step(x)), step(step(3*x))) == (9*k+8, 9*k+7)
    for c in range(1, 10001):
        v = c
        while v:
            prev = v
            if v == 1:
                x, y = 4, 5
                assert word(x, 3) == 4
                assert word(x, 3).bit_count() == word(y, 3).bit_count()
                for _ in range(3):
                    x, y = step(x), step(y)
                assert x == y
                v = 0
            elif v % 2 == 0:
                v //= 2
            else:
                v = (3*v-1)//2
                while v % 2 == 0:
                    v //= 2
                v = (v+1)//2
            assert v < prev
    print("adjacent examples 512, positive offsets 10000")


def path(x, length):
    z, j, a = x, 0, 0
    out = []
    for t in range(length+1):
        assert z << t == 3**j*x + a
        out.append((z, j, a))
        bit = z % 2
        a = 3**bit*a + (bit << t)
        z = step(z)
        j += bit
    return out


def first(seq, D, W, horizon):
    for t, (z, j, a) in enumerate(seq[:horizon+1]):
        if 1 << t >= D*3**j:
            assert 1 << t < 2*D*3**j
            if a > W*3**j:
                return None
            return t, z, j, Fraction(1 << t, 3**j)
    return None


def rule(left, right):
    t, z, i, q = left
    s, w, j, r = right
    slope = 3*q/r
    b = w-int(slope*z)
    assert slope == Fraction(2)**(t-s)*Fraction(3)**(1+j-i)
    assert 3 < 2*slope < 12
    assert w == int(slope*z) + b
    return s-t, slope, b


def pair_test():
    P, B = 13, 8
    M, F = 1 << P, 1 << B
    early, late, W = 2, 32, 141
    assert W < F <= 2*(W+1)
    live = defaultdict(list)
    rows = range(4)
    length = 74
    for j in rows:
        center = 3**j*((1 << 310)+433)
        for U in range(center - M//6 + 1, center + M//6):
            x, y = path(U, length), path(3*U, length)
            if any(x[i][0] == y[i][0] and x[i][1] == y[i][1]+1 for i in range(P+1)):
                continue
            a, b = (first(seq, early, 14, B) for seq in (x, y))
            c, d = (first(seq, late, W, length) for seq in (x, y))
            if None in (a, b, c, d) or a[0] == b[0]:
                continue
            u, h = U % F, U//F
            for v, multiplier in ((a, 1), (b, 3)):
                t, z, rank, q = v
                base, count, _ = path(multiplier*u, t)[t]
                assert rank == count
                assert z == base + (3**rank * multiplier*h << (B-t))
            live[u].append((h, j, a, b, c, d))
    repeats = 0
    for group in live.values():
        assert len({(a[0], b[0], rule(a, b)) for _, _, a, b, _, _ in group}) == 1
        assert len(group) <= len(rows)*(M//F)
        # Distinct within each role. No assertion of opposite permanent labels.
        for role in (2, 3, 4, 5):
            assert len({row[role][1] for row in group}) == len(group)
        colors = Counter(rule(c, d) for _, _, _, _, c, d in group)
        assert len(group) <= len(colors)*max(colors.values())
        buckets = Counter((j, h//16, rule(c, d)) for h, j, _, _, c, d in group)
        repeats += sum(size//2 for size in buckets.values())
    assert repeats > 0
    sizes = list(map(len, live.values()))
    print("dyadic classes, paired witnesses, largest class, same-rule pairs within 16 lifts")
    print(len(live), sum(sizes), max(sizes), repeats)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    xor_check()
    merger_check()
    pair_test()
