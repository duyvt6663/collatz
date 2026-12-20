"""Finite checks of the depth minimum, CRT prepending and fiber claims."""
from itertools import combinations


def trace(x, n):
    a = 0
    odds = [0]
    states = [x]
    for _ in range(n):
        bit = x % 2
        a += bit
        x = (3 ** bit * x + bit) // 2
        states.append(x)
        odds.append(a)
    return states, odds


def good_words(u):
    r = 4 * u
    for positions in combinations(range(r), 3 * u):
        odds = 0
        c = 0
        for j in range(r):
            if j in positions:
                odds += 1
                c = 3 * c + 2**j
            if 3**odds <= 2**(j+1):
                break
        else:
            yield c


if __name__ == "__main__":
    total = 0
    for u in (1, 2):
        length = 9
        words = list(good_words(u))
        print("good words", 4*u, 3*u, len(words))
        modulus = 3**(3*u)
        r = 4*u
        lifts = {}
        expected = 0
        for y in range(1, 513):
            _, odds = trace(y, length)
            if any(modulus * 3**a < 2**(j+r) for j, a in enumerate(odds)):
                continue
            for c in words:
                expected += 1
                t = ((c * pow(2, -r, modulus) - y)
                     * pow(2, -length, modulus)) % modulus + modulus
                y2 = y + t * 2**length
                x, rem = divmod(2**r * y2 - c, modulus)
                assert not rem and x > 0
                states, a = trace(x, r+length)
                assert states[r] == y2
                assert all(3**b > 2**j for j, b in enumerate(a) if j)
                assert x not in lifts.setdefault(t, set())
                lifts[t].add(x)
                total += 1
        assert max(len(v) for v in lifts.values()) * modulus >= expected
        for xs in lifts.values():
            assert 3*modulus*(max(xs) - min(xs)) <= 3*512*2**r + r*modulus
    for n in range(1, 15):
        fibers = {}
        for x in range(1, 1025):
            states, odds = trace(x, n)
            j = min(range(n+1), key=lambda i: 3**odds[i] * 2**(n-i))
            v = 2**j * states[j] - 3**odds[j]*x
            assert 0 <= 3*v <= j*2**j
            if j == 0:
                fibers.setdefault((states[-1], odds[-1]), []).append(x)
        for xs in fibers.values():
            assert 3*(max(xs)-min(xs)) <= n
    print(total, "lift identities and", 14*1024, "minimum and fiber checks passed")
