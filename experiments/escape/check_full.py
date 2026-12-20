"""Check the full certificate, the shortcut at binary cutoffs and two failure modes."""

from fractions import Fraction
from itertools import islice
from functools import lru_cache


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def orbit(x, f):
    while True:
        yield x
        x = f(x)


def scan(B, n, f):
    earlier = set()
    live, clear = set(), set()
    for x in range(1, B + 1):
        states = set(islice(orbit(x, f), n + 1))
        if x > 1 and states.isdisjoint(earlier):
            live.add(x)
            if len(states) == n + 1:
                clear.add(x)
        earlier.update(states)
    return live, clear


def test_meetings():
    # A fixed cycle with a transient incoming branch. The least start is 3.
    def loop(x):
        return {3: 5, 5: 7, 7: 5}.get(x, step(x))

    def runaway(x):
        return x + 2 if x >= 3 and x % 2 else step(x)

    for f in (step, loop, runaway):
        B = 64
        paths = {x: list(islice(orbit(x, f), 33)) for x in range(1, B + 1)}
        prev = set(paths) - {1}
        for n in range(33):
            live, clear = scan(B, n, f)
            assert live <= prev
            prev = live
            brute = {x for x in range(2, B + 1)
                     if all(paths[x][i] != paths[y][j]
                            for y in range(1, x)
                            for i in range(n + 1) for j in range(n + 1))}
            assert brute == live
            assert clear == {x for x in live if len(set(paths[x][:n + 1])) == n + 1}
            for x in live - clear:
                assert f is loop and 1 not in paths[x]
            if f is not step:
                assert 3 in live
                assert (3 in clear) == (f is runaway or n < 3)
                assert sum(Fraction(1, x) for x in live) >= Fraction(1, 3)
    assert scan(4105, 81, step)[0] == set()
    print("Meeting lists matched direct checks at 99 horizons. Both synthetic failures detected.")
    print("The genuine full list through 4105 is empty at step 81.")


@lru_cache(maxsize=None)
def best(z, n):
    """Best odd count and least starting integer, including all inverse branches."""
    if n == 0:
        return 0, -z
    result = best(2 * z, n - 1)
    if z % 3 == 2:
        k, negx = best((2 * z - 1) // 3, n - 1)
        result = max(result, (k + 1, negx))
    return result


def selected(x, n):
    z, k = x, 0
    for _ in range(n):
        k += z % 2
        z = step(z)
    if best(z, n) != (k, -x):
        return False
    return all((3**k << j) > (3**best(z, j)[0] << n)
               for j in range(2 * n + 1) if j != n)


def test_period():
    total = passes = 0
    for n in range(1, 6):
        power = 1
        while power < 2**n:
            power *= 3
        period = power << n
        for x in range(1, period + 1):
            ok = selected(x, n)
            assert selected(x + period, n) == ok
            if ok:
                passes += 1
                assert all(selected(x, m) for m in range(n))
            z, k = x, 0
            for _ in range(n):
                k += z % 2
                z = step(z)
            for B in (1 << n, 2 << n, period):
                assert (x <= B) == (z << n <= B * 3**k)
            assert (z << n <= x * 3**k) == (x % (1 << n) == 0)
            total += 1
        best.cache_clear()
    print("Direct inverse checks of period and height:", total, "pairs,", passes, "winners.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    test_meetings()
    test_period()
