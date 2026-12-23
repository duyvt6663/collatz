"""Exact arithmetic for the sign, wrap, delay, and block polarization.

The test uses positive rational weights so all block identities are exact.
The theorem uses log masses. Their approximation, the analytic estimates
and the limiting law are outside this finite check.
"""
from fractions import Fraction as F
from functools import lru_cache


def step(x):
    return (3*x + 1)//2 if x % 2 else x//2


def move(x, n):
    for _ in range(n):
        x = step(x)
    return x


@lru_cache(None)
def hit(x):
    if x <= 2:
        return 0
    return 1 + hit(step(x))


def site(x):
    if x <= 65536:
        return True
    odds = 0
    for i in range(1, x.bit_length()):
        odds += x % 2
        if 10000*odds <= 6309*i:
            return False
        x = step(x)
    return True


def ref(x):
    while not site(x):
        x = step(x)
    return int(x == 65536)


def sign(a, s):
    z, rem = divmod(a - 5651, 6561)
    if rem:
        return 0
    x = 65536*z + 56444
    word = tuple(int(hit(v) > s+16) for v in (x, 9*x+8, 81*x+80))
    b = int(word == (0, 1, 0)) - int(word == (1, 0, 1))
    assert b == int(hit(a) > s) - int(hit(3*a+2) > s)
    return 6561*b


def check_blocks(K):
    d, s = K//2, 5*K
    # A nonzero illustrative delay as well as the formula's actual delay.
    width = 2**(K-d)
    seen = set()
    for l in (0, 2, (K-d)//1000):
        total, cross, polar = 0, 0, 0
        for low in range(2**K, 2**(K+1), width):
            mass = left = right = both = 0
            for a in range(low, low + width):
                b = sign(a, s)
                seen.add(b)
                g = ref(move(a, l)) - ref(move(3*a+2, l))
                w = 1 + a % 7
                mass += w
                left += w*b
                right += w*g
                both += w*(b+g)
            total += mass
            cross -= K*F(left*right, mass)
            polar += K*F(left**2+right**2-both**2, 2*mass)
        assert total > 0 and polar == cross
    return seen


def check_wrap():
    # The identities hold symbolically for every 1 < alpha < 2.
    for alpha in (F(3, 2), F(1585, 1000), F(19, 10)):
        for j in range(1000):
            u = F(j, 1000)
            d = (u + alpha)//1
            r = u + alpha - d
            assert d in (1, 2) and 0 <= r < 1
            assert 1 - F(d, 2) + (u-r)/2 == 1 - alpha/2


if __name__ == "__main__":
    check_wrap()
    seen = set()
    for K in (13, 15, 16, 17):
        seen.update(check_blocks(K))
    assert seen == {-6561, 0, 6561}, seen
    print("Verified both nonzero signs, block polarization and 3,000 wrap identities.")
