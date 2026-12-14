"""Independent W108 and W111 checks, and N123's pure runs."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from runpy import run_path

from graph import advance
from seeds import UV, bits, follow, lift, rows, step


def reverse(x, depth, sign=1, odds=0):
    """Enumerate all positive predecessors at exact shortcut time depth."""
    if not depth:
        yield odds, x
        return
    yield from reverse(2*x, depth-1, sign, odds)
    y, rem = divmod(2*x-sign, 3)
    if not rem and y > 0:
        yield from reverse(y, depth-1, sign, odds+1)


def pure():
    maxima = [max(reverse(1, 2*k-1))[0] for k in range(1, 23)]
    assert maxima == list(range(21))+[22]
    print("pure twos, maxima at 1,3,...,43", maxima)
    assert (22, 251) in reverse(1, 43)


def shortest(limit):
    # Upper bound for a suffix with at most two consecutive twos.
    # cap[r] allows a preceding run of r twos.
    cap = [Fraction(0)]*3
    for _ in range(limit-1):
        cap = [(1+max(2*cap[0], 4*cap[r+1] if r < 2 else 0))/3 for r in range(3)]
    layer = [((2,), (1,), 0, c) for c in range(4, int(cap[1])+1, 6)]
    for _ in range(1, limit):
        new = []
        wins = []
        for u, v, h, c in layer:
            for t in (1, 2):
                if t == 2 and u[-2:] == (2, 2):
                    continue
                result = advance(t, h, c)
                if result is None:
                    continue
                p, q = result
                row = (u+(t,), v+(h+t-p,), p, q)
                if p == q == 0:
                    wins.append(row)
                else:
                    new.append(row)
        if wins:
            return wins
        layer = new


def w108():
    (win,) = shortest(21)
    u, v, _, _ = win
    pair = []
    for word in (u, v):
        x, z, _, place = lift(0, 0, 1, 1, bits(word), 1)
        pair.append(x if z & 1 else x+place)
    x, y = pair
    end = follow(x, u)
    assert end == follow(y, v) and sum(u) == sum(v)+1
    print(len(u), ''.join(map(str, u)), ''.join(map(str, v)), x, y, end)
    checked = 0
    for seed in range(1, 2**14):
        states = [seed]
        for _ in range(14):
            states.append(step(states[-1]))
        if not seed & 1 or not states[-1] & 1:
            continue
        odds = [i for i, x in enumerate(states) if x & 1]
        gaps = [j-i for i, j in zip(odds, odds[1:])]
        if max(gaps) > 2 or any(a == b == 2 for a, b in zip(gaps, gaps[1:])):
            continue
        for i, x in enumerate(states[:-1]):
            actual = sum(z & 1 for z in states[i:-1])
            winners = {z for k, z in reverse(states[-1], 14-i) if k >= actual}
            assert x in winners and winners <= {x, x+1-(x & 1)}
            assert max(reverse(states[-1], 14-i))[0] == actual
            checked += 1
    print("individual date checks", checked)


def triples():
    found = {}
    for x, y, label in rows(UV, 19, endpoint=True):
        if x > 2**76:
            continue
        n = len(label)
        while True:
            word = []
            for _ in range(4):
                word.append(y % 2)
                y = step(y)
            if not y & 1 or tuple(word) not in (bits(UV[0]), bits(UV[1])):
                break
            n += 1
        assert x not in found
        found[x] = n
    print(sorted(Counter(found.values()).items()))
    peak = max(found.values())
    (seed,) = [x for x, n in found.items() if n == peak]
    print("maximum and smallest witness", peak, seed)
    print(sha256(str(sorted(found.items())).encode()).hexdigest())
    x, letters = seed, ''
    for _ in range(peak):
        triple = []
        for _ in range(3):
            assert x & 1
            x = 3*x+1
            length = 0
            while not x & 1:
                x //= 2
                length += 1
            triple.append(length)
        letters += 'UV'[UV.index(tuple(triple))]
    tail = ''
    end = x
    for _ in range(4):
        tail += str(x % 2)
        x = step(x)
    print(len(found), letters, end, tail)
    return found


if __name__ == '__main__':
    pure()
    w108()
    found = triples()
    # Reference used only after computing the independent dictionary.
    assert found == run_path('astra/triples.py')['affine']()
    print("all W111 dictionary entries matched")
