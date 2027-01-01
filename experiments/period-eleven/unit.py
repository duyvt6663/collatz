"""Integer checks for the translated-interval argument. Run python3 -I -B unit.py."""
from fractions import Fraction

LINKS = {1: (80, 85), 2: (160, 170), 4: (340, 341),
         5: (416, 424), 7: (592, 596), 8: (680, 682)}


def step(x):
    return (3*x+1) >> 1 if x & 1 else x >> 1


def orbit(x, n):
    b = 0
    for _ in range(n):
        b += x & 1
        x = step(x)
    return x, b


def first(x):
    for i in range(1001):
        if x == 1:
            return i
        x = step(x)
    raise AssertionError(x)


def constants():
    assert 385**256 < 2*384**256
    assert 3**131 < 2**208
    assert 3**96 < 2**199 and 3**(96*8+1) < 2**(199*8)
    v = 8*Fraction(29, 30)**2-4
    assert v > 0 and v**2 > 12 and 8*29**64 < 30**64
    assert Fraction(385*9, 384*8) < Fraction(5, 4) and 5**3 < 2*4**3
    print("Maximum hit date through 128:", max(map(first, range(1, 129))))


def families():
    cases = inputs = 0
    for m in range(1, 4):
        h = 256*m
        d = 200*h
        u = (1 << (d-h))+37
        for p in range(1, 2**m+1):
            if first(p) > 5*m:
                continue
            z, a = orbit(p, h)
            dst = z + 3**a*u
            assert orbit(p+(u << h), h) == (dst, a)
            group = [dst]
            for _ in range(2*m):
                kids = []
                for parent in group:
                    q, t = divmod(parent, 9)
                    kids.extend(c+768*q for c in LINKS[t])
                group = kids
            assert len(set(group)) == len(group) == 2**(2*m)
            for y in group:
                assert 0 < y <= 1 << (d-32*m) and y % 3
                assert orbit(y, 16*m) == (dst, 2*m)
            cases += 1
            inputs += len(group)
    print("Translated positions and common-date inputs:", cases, inputs)


def restore():
    old = extra = 0
    for z in range(1, 13):
        for a in range(5):
            for u in range(9):
                dst = z+3**a*u
                stack = [(dst, 0, 0)]
                while stack:
                    y, n, b = stack.pop()
                    if b <= a:
                        root = y-(1 << n)*3**(a-b)*u
                        assert root > 0 and orbit(root, n) == (z, b)
                        old += 1
                    else:
                        path = [y]
                        for _ in range(n):
                            path.append(step(path[-1]))
                        assert path[-1] == dst
                        j = 0
                        k = 0
                        while k < a:
                            j += 1
                            k += path[n-j] & 1
                        root = path[n-j]-(u << j)
                        assert root > 0 and orbit(root, j) == (z, a)
                        r = n-j
                        assert orbit(y, r) == (root+(u << j), b-a)
                        # The additional word determines a trit class for u.
                        offset = 0
                        for i, x in enumerate(path[:r]):
                            if x & 1:
                                offset = 3*offset+(1 << i)
                        mod = 3**(b-a)
                        residue = (offset-(root << r))*pow(1 << n, -1, mod)
                        assert (u-residue) % mod == 0
                        extra += 1
                    if n < 9:
                        stack.append((2*y, n+1, b))
                        if y % 3 == 2:
                            stack.append(((2*y-1)//3, n+1, b+1))
    print("Restored words and extra-rank words:", old, extra)


def crossing():
    for bound in (2, 3, 4):
        trits = mass = Fraction(0)
        stack = [(0, 0)]
        while stack:
            r, k = stack.pop()
            if 3**k >= bound*2**r:
                trits += Fraction(1, 3**k)
                mass += Fraction(3**k, 4**r)
            elif r < 14:
                stack.extend([(r+1, k), (r+1, k+1)])
        assert 0 < bound**2*trits <= mass <= 1
    print("First-crossing inequalities through depth 14 passed")


def repeated():
    # 3 is successful. Its two visits test the date convention only.
    assert orbit(3, 5) == (1, 2) and orbit(3, 7) == (1, 3)
    for u in range(1, 257):
        assert orbit(3+96*u, 5) == (1+27*u, 2)
        assert orbit(3+128*u, 7) == (1+27*u, 3)
    print("Repeated-visit shifts:", 256)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    constants()
    families()
    restore()
    crossing()
    repeated()
