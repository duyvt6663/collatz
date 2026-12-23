"""Check signs, finite clocks, the dyadic recursion and the terminal norm."""
from fractions import Fraction
from functools import lru_cache
from itertools import product


def step(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


@lru_cache(None)
def label(x, t):
    if x in (1, 2):
        return 0
    if not t:
        return 1
    return label(step(x), t-1)


def triple(z, t):
    x = 65536*z + 56444
    bits = tuple(label(v, t) for v in (x, 9*x+8, 81*x+80))
    return int(bits == (0, 1, 0)) - int(bits == (1, 0, 1))


def contrast(values, b):
    size = len(values) >> b
    half = size//2
    assert half and len(values) == size*2**b
    return tuple(Fraction(sum(values[i:i+half])-sum(values[i+half:i+size]), size)
                 for i in range(0, len(values), size))


def energy(vector):
    return sum(v*v for v in vector)/len(vector)


def check_clocks():
    count = 0
    seen = set()
    for z in range(384):
        a = 6561*z + 5651
        for t in range(0, 210, 3):
            value = triple(z, t+16)
            assert value == label(a, t) - label(3*a+2, t)
            seen.add(value)
            count += 1
        label.cache_clear()
    assert seen == {-1, 0, 1}
    print(count, "finite reversal signs at matched clocks")


def check_telescope():
    cases = 0
    for t, H in product((0, 3, 17, 35, 94), range(5, 13)):
        for b in range(1, (H-1)//2+1):
            at_start = contrast([label(v, t) for v in range(4**b, 2*4**b)], b)
            total = list(contrast([label(v, t+H-2*b)
                                   for v in range(2**H, 2**(H+1))], b))
            for j in range(2*b, H):
                s = t+j-2*b
                signed = [label(v, s)-label(3*v+2, s)
                          for v in range(2**j, 2**(j+1))]
                total = [x+y/2 for x, y in zip(total, contrast(signed, b))]
            assert tuple(total) == at_start
            cases += 1
        label.cache_clear()
    print(cases, "exact telescoping checks")


def check_endpoint():
    cases = 0
    for v in product((0, 1), repeat=8):
        total = sum(energy(contrast(v, b)) for b in range(3))
        mean = Fraction(sum(v), len(v))
        assert total == mean-mean**2
        cases += 1
    print(cases, "exact terminal energy checks")


if __name__ == '__main__':
    check_clocks()
    check_telescope()
    check_endpoint()
