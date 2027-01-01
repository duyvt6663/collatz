"""Finite checks for the common-translation argument. Run with assertions enabled."""

from fractions import Fraction


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def orbit(x, n):
    k = 0
    for _ in range(n):
        k += x % 2
        x = step(x)
    return x, k


def hit(x):
    for i in range(10000):
        if x == 1:
            return i
        x = step(x)
    raise ValueError("arrival not checked")


def stop(x, h):
    z = x
    r = 1
    k = 0
    for i in range(10000):
        if (1 << i) >= h*r:
            diff = (z << i)-r*x
            assert 0 <= diff and (1 << i) < 2*h*r
            return i, k, z, (4*diff) >> i
        if z % 2:
            r *= 3
            k += 1
        z = step(z)
    raise ValueError("no crossing found")


def move(g, u, p):
    # Use actual positive representatives of the normalized equation.
    x = 2*3**abs(g)*(1+abs(u))
    if g < 0:
        x += (-u) % (3**-g)
    if x % 2 != p:
        x += 3**max(0, -g)
    y, r = divmod(3**max(0, g)*x+u, 3**max(0, -g))
    assert x % 2 == p and not r and y > 0
    j = g + y % 2 - p
    return j, 3**max(0, -j)*step(y)-3**max(0, j)*step(x)


def steer(g, u):
    # Count down with the lower exponent first, reversing orientation if needed.
    if g < 0:
        return 0, -steer(-g, -u)[1]
    while g:
        if (g, u) == (1, 1):
            for p in (0, 1, 1, 0, 1):
                g, u = move(g, u, p)
            assert (g, u) == (0, -1)
        elif u % 2:
            g, u = move(g, u, 1)
        else:
            s = (3**g-1) & -(3**g-1)
            p = int(u % (2*s) == 0)
            g, u = move(g, u, p)
    assert u
    return g, u


def normal(g, u):
    g, u = steer(g, u)
    while abs(u) > 1:
        old = abs(u)
        sign = 1 if u > 0 else -1
        u = old
        if u % 2 == 0:
            g, u = move(g, u, 0)
        else:
            g, u = move(g, u, 1)
            while u % 2 == 0:
                g, u = move(g, u, 0)
            g, u = move(g, u, 0)
        assert g == 0 and 0 < abs(u) < old
        u *= sign
    if u == 1:
        for p in (0, 0):
            g, u = move(g, u, p)
        assert (g, u) == (1, 1)
        g, u = steer(g, u)
    assert (g, u) == (0, -1)
    assert move(g, u, 0) == (1, -1)


def example():
    # Small analogue with common residue mod 4 and thresholds 2 and 512.
    base = (10280, 10292, 10272)
    assert len({x % 4 for x in base}) == len({x//32 for x in base}) == 1
    h1 = 7
    h2 = ((1 << 30)-640)//729
    shift = (h1 << 19) + (h2 << 22)
    for x in base:
        assert stop(x, 512) == (14, 3, 17, 0)
        assert stop(3*x, 512) == (19, 6, 43, 0)
        assert orbit(x, 19) == (5, 5) and orbit(3*x, 19) == (43, 6)
        u = x + shift
        for a in (x, u):
            assert stop(a, 2) == (1, 0, a//2, 0)
            assert stop(3*a, 2) == (1, 0, 3*(a//2), 0)
        for b in (1, 3):
            t, j, z, c = stop(b*x, 512)
            assert stop(b*u, 512) == (t, j, z+3**j*((b*shift) >> t), c)
        assert orbit(x+(h1 << 19), 22) == (640, 6)
        assert orbit(3*(x+(h1 << 19)), 22) == (1919, 6)
        assert orbit(u, 22) == (2**30, 6)
        assert orbit(3*u, 22) == (3*2**30-1, 6)
        assert orbit(u, 52) == (1, 6)
        assert orbit(3*u, 52) == (3**31-1, 36)
        assert hit(u) == 52 and hit(3*u) == 309
    print("Base inputs", base, "translation", shift)
    print("Common records at date 22 and both first arrivals verified at 52 and 309.")


def prefix_check():
    # In the first two lengths verify the inverse congruence,
    # all returned bits and the interval margin.
    tested = 0
    for k in (1, 2):
        length = 4*k
        base = 3**(3*k)
        for mask in range(1 << length):
            word = [(mask >> i) & 1 for i in range(length)]
            if sum(word) != 3*k:
                continue
            a = 1
            num = 0
            for i, bit in enumerate(word):
                if bit:
                    a *= 3
                    num = 3*num+(1 << i)
                if (1 << (i+1)) > a:
                    break
            else:
                assert a == base and 3*num <= length*base
                for y in range(1, 9):
                    step_h = 1 << 11
                    h = base + ((num-(y << length))*pow(step_h << length, -1, base)) % base
                    target = y+step_h*h
                    x, rem = divmod((target << length)-num, base)
                    assert rem == 0 and x > 0
                    for bit in word:
                        assert x % 2 == bit
                        x = step(x)
                    assert x == target
                    tested += 1
    assert tested > 0
    # b = ceil(n-D)+1, including the last update of size one.
    for ell in range(1, 65):
        k = 1
        while 27**k < 1 << (ell+4*k):
            k += 1
        n = 8*ell+20
        b = n+4*k-(27**k).bit_length()+2
        assert b <= n
        assert Fraction(1 << (n+4*k), 27**k)+Fraction(4*k, 3)+1 <= (1 << b)
    print(tested, "inverse-word lifts and 64 rounded width checks.")


def check():
    n = 0
    for g in range(-9, 10):
        for u in range(-128, 129):
            if (g, u) != (0, 0):
                normal(g, u)
                n += 1
    print(n, "live states steered to (1,-1).")
    for v in range(1, 65):
        for m in range(33):
            assert orbit(v << m, m) == (v, 0)
            assert orbit((3*v << m)-1, m) == (3**(m+1)*v-1, m)
    print(64*33, "exact paired transfers.")
    # 3^q < 2^.999993 and 1-H(q)>.050040. Reduce exponents first.
    assert 3**630925 < 2**999993
    assert 25237**126185 * 14763**73815 * 2**189992 > 40000**200000
    assert Fraction(50040, 10**6)*Fraction(9993, 1000) > Fraction(1, 2)
    sigma = Fraction(9050797, 10**7)
    assert (1-sigma)*Fraction(5268,1000) - (2-sigma)/100000 > Fraction(1,2)
    print("Both width budgets pass. The second assumes W10652 (2).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    example()
    prefix_check()
    check()
