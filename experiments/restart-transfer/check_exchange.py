"""Exact weights for the four-state sieve and finite checks for the delayed pairs."""
from collections import defaultdict
from fractions import Fraction as F


CORE = ((0, 1), (1, -1), (1, 2), (1, 1))
ZERO = (0, 0)


def update(state, p):
    k, c = state
    q = (p+c) % 2
    r = k+q-p
    if r < 0:
        # k=0, x odd and y even. The new high-count side is T(x).
        return 1, (1-3*c)//2
    new_c, rem = divmod(3**q*c + q - 3**r*p, 2)
    assert not rem
    return r, abs(new_c) if r == 0 else new_c


def check_weights():
    z, lam = F('.21'), F('1.13938')
    weights = dict(zip(CORE, map(F, ('1', '.90590', '.23335', '.03223'))))
    assert lam > 2*z
    assert lam**20000 < z**2280 * 2**8899   # .44495 exponent
    expected = [
        [(1, 2), (1, -1)],
        [(2, -1), (0, 1)],
        [(1, 1), (1, 2)],
        [(2, 2), ZERO]
    ]
    for start, pair in zip(CORE, expected):
        assert [update(start, p) for p in (0, 1)] == pair
        active = {start: 1}
        cost = F(0)
        for j in range(1, 13):
            new = defaultdict(int)
            for state, multiplicity in active.items():
                for p in (0, 1):
                    child = update(state, p)
                    if child != ZERO:
                        new[child] += multiplicity
            part = sum(new.pop(state, 0)*w for state, w in weights.items())
            cost += z**(j-1)*part/lam**j
            active = new
        cost += (z/lam)**12 * sum(active.values()) * 2/(lam-2*z)
        assert cost < weights[start]
        print('Return cost ratio for', start, '=', round(float(cost/weights[start]), 9))


def check_exponents():
    # 0.61*h(0.795) > 0.4464 and 0.61*h(0.8) < 0.441.
    assert (200**200)**61 > (159**159 * 41**41)**61 * 2**8928
    assert (5**5)**122 < (4**4)**122 * 2**441
    assert 2**15849 < 3**10000 < 2**15850
    a, b = F('1.5849'), F('1.585')
    assert (F('.39')+F('.795')*F('.61'))*a > 1+F('.385')
    assert (F('.8')*b-1)*F('.61') + (b-1)*F('.385') < F('.39')
    assert 4**10000 * 2**15849 < 5**15849   # (5/2)^alpha > 4


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def check_words():
    # Check the affine transitions and the sharp count restricted to k<=1.
    for length in range(1, 14):
        alive = 0
        for start in range(2**length, 2**(length+1)):
            x, y, u, v = start, start+1, 0, 0
            state = CORE[0]
            for _ in range(length):
                nxt = update(state, x % 2)
                u, v, x, y = u+x%2, v+y%2, step(x), step(y)
                if u > v or (u == v and x > y):
                    x, y, u, v = y, x, v, u
                state = v-u, y-3**(v-u)*x
                assert state == nxt
                if state == ZERO or state[0] > 1:
                    break
            else:
                alive += 1
        assert alive == length+1
    print('Four-state word counts checked through length 13')


if __name__ == '__main__':
    assert __debug__
    check_weights()
    check_exponents()
    check_words()
