"""Replay the finite trit sample, including both genuine signs of the map."""
from itertools import product


def step(x, sign):
    return (3*x+sign)//2 if x % 2 else x//2


def affine(bs):
    num, k = 0, 0
    for j, bit in enumerate(bs):
        if bit:
            num = 3*num + 2**j
            k += 1
    return k, num


def check(n, sign=1):
    seen = set()
    b, d = 7**n, 8**n
    root_mass = 0
    mx = 0
    for bs in product((0, 1), repeat=n):
        k, num = affine(bs)
        p, h = 3**k, 2**n
        a = (sign*num*pow(h, -1, p)-1) % p + 1
        x, rem = divmod(h*a-sign*num, p)
        assert not rem and x > 0
        assert x <= h and x not in seen
        seen.add(x)
        y = x
        for bit in bs:
            assert y % 2 == bit
            y = step(y, sign)
        assert y == a
        assert p*x + sign*num == h*a
        root_mass += p
        # Clearing denominators in pi(w) Z_n(w) = 1 / D_n(w)^2.
        left = d*h*a-(d-b)*sign*num
        right = p*d*x + b*sign*num
        assert left == right > 0
        if sign == 1 and a > 2:
            assert 36**n*7**n*a <= 35**n*4**n*p*x
            assert 36**n*left <= (36**n+35**n)*p*d*x
            mx = max(mx, x)
    assert root_mass == 4**n
    assert len(seen) == h
    return mx


def prescribed_cycles():
    # On 3x-1 the real inverse error has the opposite sign and these
    # positive cycles persist. The normalized inverse sample keeps them.
    for start in (5, 7, 10, 17, 25, 37):
        y = start
        k = num = 0
        for i in range(1, 301):
            if y % 2:
                k += 1
                num = 3*num+2**(i-1)
            y = step(y, -1)
            assert y > 2
            if 3**k >= y:
                a = (-num*pow(2**i, -1, 3**k)-1) % 3**k+1
                assert a == y
                assert 2**i*a+num == start*3**k
                assert 0 < num < start*3**k
    # For 3x+1 every tested input gets the 49/48 ratio once in {1,2}.
    seen = 0
    for x in range(1, 4097):
        y = x
        k = t = 0
        while y > 2:
            k += y % 2
            y = step(y, 1)
            t += 1
            assert t < 2000
            assert 36**t*7**t*y <= 35**t*4**t*3**k*x
        for _ in range(3):
            z = step(y, 1)
            assert step(z, 1) == y
            assert y % 2 + z % 2 == 1
            assert 48*7**(t+2)*y*4**t*3**k == 49*7**t*y*4**(t+2)*3**(k+1)
            t, k = t+2, k+1
        seen += 1
    return seen


if __name__ == "__main__":
    for n in range(17):
        check(n)
        check(n, -1)
    print("131071 words per sign, 6 minus-sign periodic starts,",
          prescribed_cycles(), "plus-sign arrivals")
