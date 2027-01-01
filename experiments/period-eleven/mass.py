"""Integer checks for the affine run mass. Python 3.10+, standard library only."""

from fractions import Fraction


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def count(x, t):
    total = 0
    for _ in range(t):
        total += x & 1
        x = step(x)
    return total


def periods():
    """Check all lengths simultaneously at a given depth by two calculations."""
    words = balances = 0
    for t in range(17):
        size = 1 << t
        limit = t//2 + 2
        counts = [count(3*v+2, t) for v in range(size)]
        assert len({(9*v+5) % size for v in range(size)}) == size
        front, back, high = [[0]*limit for _ in range(3)]
        support = 0
        for v in range(size):
            words += 1
            r0 = 1+counts[v]
            lo = r0
            x, w = 3*v+2, v
            tail_min, tail_max = t+4, 0
            for i in range(limit):
                j = i+1
                x = 9*x-1
                w = (9*w+5) % size
                assert x % (3*size) == 3*w+2
                rank = 2*j+1+counts[w]
                if t <= 11 or v % 64 == 0:
                    assert rank == 2*j+1+count(x, t)
                tail_min = min(tail_min, rank)
                tail_max = max(tail_max, rank)
                a = max(0, tail_min-r0)
                c = max(0, lo-rank)
                beta = max(0, r0-tail_max)
                assert a-c == tail_min-lo
                assert max(c, beta) <= max(0, r0-rank)
                if 2*j >= t:
                    assert not c
                if i:
                    assert a <= prev
                front[i] += a
                back[i] += c
                high[i] += beta
                prev = a
                lo = min(lo, rank)
            support += (prev > 0)
        for i in range(limit):
            assert front[i]-back[i] == 2*size
            balances += 1
        assert front[-1] == 2*size
        if t in (0, 4, 8, 12, 16):
            print("t", t, "words", size, "sum psi", front[-1], "positive", support)
        if t == 16:
            print("t 16, b 1..10, sums of C", back)
            print("t 16, b 1..10, sums of B", high)
    print("Complete words", words, "balances", balances)


def child(d, c, e):
    """Lift an actual representative of the requested parity."""
    x = 2*(abs(c)+1)+e
    y = (3**d)*x+c
    f = y & 1
    new_d = d+f-e
    assert new_d >= 0
    return new_d, step(y) - 3**new_d * step(x)


def ties():
    state = (1, 1)
    states = []
    for e in (0, 1, 1, 0, 1):
        state = child(*state, e)
        states.append(state)
    assert states == [(2, 2), (2, -1), (1, -2), (1, -1), (0, -1)]
    for c in range(-4096, 4097):
        if c & 1:
            assert child(1, c, 1) == (0, (c-1)//2)
            assert c == 1 or child(1, c, 1)[1] != 0
        else:
            a, b = child(1, c, 0), child(1, c, 1)
            assert a == (1, c//2) and b == (1, 3*c//2-1)
            assert (a[1]-b[1]) % 2 == 1
            if c:
                for e in range(2):
                    assert child(0, c, e) == (0, 3**e*c//2)
    assert Fraction(2, 1)/Fraction(503, 100) < Fraction(3977, 10000)
    print("Distinct tie path", states, "signed shift checks", 8193)


def sites():
    k = 65536
    assert (3*k+1)**6309 < k**6309 * 2**10000
    for n in range(2, k+1):
        x = n
        for _ in range(1000):
            x = step(x)
            if x < n:
                break
        assert x < n
    print("Verified strict descent for integers 2 through", k)
    print("Verified (3+1/K)^0.6309 < 2 at K =", k)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    periods()
    ties()
    sites()
