"""Exact lower certificate for the expected absolute adjusted count gap."""
from collections import Counter
from functools import lru_cache


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


@lru_cache(None)
def successors(state):
    # Orient the arms so y=3**d x+e, d>=0. Cancel the unknown high quotient.
    d, e = state
    pair = []
    for x in (0, 1):
        y = 3**d*x + e
        k = d + y % 2 - x
        if k < 0:
            assert k == -1
            pair.append((1, step(x)-3*step(y)))
        else:
            pair.append((k, step(y)-3**k*step(x)))
    return tuple(pair)


def replay(depth):
    states = Counter({(1, 2): 1})
    for n in range(1, depth+1):
        future = Counter()
        for state, copies in states.items():
            for new in successors(state):
                future[new] += copies
        states = future
        # At gap zero, normalize both orientations by |e|.
        law, direct = Counter(), Counter()
        for (d, e), copies in states.items():
            law[d, e if d else abs(e)] += copies
        stopped = 0
        for a in range(2**n):
            x, y, d = a, 3*a+2, 1
            first = None
            for j in range(1, n+1):
                d += y % 2 - x % 2
                x, y = step(x), step(y)
                if not d and first is None:
                    first = j
                    # Lift the first tie by one full input period.
                    u, v = a + 2**j, 3*(a + 2**j) + 2
                    for _ in range(j):
                        u, v = step(u), step(v)
                    assert v-u == y-x
            if first is None:
                assert d > 0
                stopped += d
            if d < 0:
                x, y, d = y, x, -d
            e = y - 3**d*x
            direct[d, e if d else abs(e)] += 1
        assert law == direct
        assert stopped == 2**n


def certificate():
    states = {(1, 2): 1}
    numer = 1
    n = 220
    for _ in range(n):
        future = {}
        numer *= 2
        for (d, e), count in states.items():
            if d == 0 and e % 2:
                numer += 2*count
            for k, f in successors((d, e)):
                if k <= 6 and abs(f) <= 128*3**k and (k or f):
                    future[k, f] = future.get((k, f), 0) + count
        states = future
    assert 1000*numer > 2357 * 2**n
    assert 2357*34 > 80000
    print(f"Lower bound on U is {numer}/2^{n} > 2357/1000.")


if __name__ == "__main__":
    replay(14)
    certificate()
