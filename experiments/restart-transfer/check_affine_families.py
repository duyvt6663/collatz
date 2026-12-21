"""Finite arithmetic checks for AffineFamilies.md and LogSpectrum.md."""
from itertools import product
from math import comb


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def iterate(x, t):
    h = 0
    for _ in range(t):
        h += x%2
        x = step(x)
    return h, x


def forms():
    # Verify sorted charge, offset recursion and cancellation of the high state.
    checks = 0
    for r in range(1, 4):
        arms = list(product(range(r+1), range(-(1 << r), (1 << r)+1)))
        for x in range(2**12, 2**12+128):
            states = [(a, 3**a*x+b, b) for a, b in arms]
            for t in range(7):
                active = sorted(set(states))
                gap = 0
                for g, w, E in active:
                    assert w*(2**t) == (3**g)*x + E
                for (g, w, E), (h, v, F) in zip(active, active[1:]):
                    gap += h-g
                    assert (v-3**(h-g)*w)*(2**t) == F-3**(h-g)*E
                assert gap == active[-1][0]-active[0][0]
                next_states = []
                for g, w, E in active:
                    p = w % 2
                    next_states.append((g+p, step(w), 3**p*E+p*(2**t)))
                changes = sum(a != b for a, b in zip(next_states, next_states[1:]))
                assert len(set(next_states))-1 <= changes
                checks += len(active)
                states = next_states
    return checks


def scaled():
    checks = 0
    for r in (1, 2, 3):
        for p in range(-r, r+1):
            for q in range(-r, r+1):
                for w in range(6**r):
                    for numerator in range(4):
                        z = 2**15
                        raw = (4*(6**r*z+w)+numerator)
                        x = (raw*2**max(0, p)*3**max(0, q)) // (
                            4*2**max(0, -p)*3**max(0, -q))
                        b = x-2**(r+p)*3**(r+q)*z
                        h, y = iterate(x, r+p)
                        k, v = iterate(b, r+p)
                        assert h == k and y == 3**(r+q+k)*z+v
                        checks += 1
    return checks


def drift():
    checks = 0
    for q in range(1, 9):
        counts = [0]*(2*q+1)
        for w in range(4**q):
            x = 1234567
            k, v = iterate(w, 2*q)
            h, y = iterate(4**q*x+w, 2*q)
            assert h == k and y == 3**k*x+v
            counts[k] += 1
            checks += 1
        assert counts == [comb(2*q, h) for h in range(2*q+1)]
    return checks


if __name__ == '__main__':
    assert __debug__
    print(forms(), 'affine active forms')
    print(scaled(), 'rounded scale identities')
    print(drift(), 'dyadic jitter lifts')
