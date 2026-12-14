"""Direct integer controls for both signs. No modular joins in the oracle."""
from itertools import product

from graph import advance
from seeds import G, UV, census, rows


def walk(x, n, sign):
    parity = ''
    for _ in range(n):
        if x % 2:
            parity += '1'
            x = (3*x+sign)//2
        else:
            parity += '0'
            x //= 2
    return parity, x


def digits(gaps):
    return ''.join('1'+'0'*(t-1) for t in gaps)


def check_seeds(alphabet, n, sign):
    width = sum(alphabet[0])
    codes = {digits(w): str(i) for i, w in enumerate(alphabet)}
    length = n*width

    def scan(xs):
        result = {}
        for x in xs:
            y, label = x, ''
            for _ in range(n):
                word, y = walk(y, width, sign)
                if y % 2 == 0 or word not in codes:
                    break
                label += codes[word]
            else:
                result[x] = y, label
        return result

    expected = {x: (y, w) for x, y, w in rows(alphabet, n, sign, True)}
    assert len(expected) == len(alphabet)**n
    if length <= 20:
        actual = scan(range(1, 2 << length))
    else:
        # Real G blocks have 84 steps each. Check local intervals, including
        # representatives with the endpoint bit deliberately inverted.
        assert not scan(range(1, 2**17+1))
        trials = {z+d for x in expected for z in (x, x ^ (1 << length))
                  for d in range(-64, 65)}
        actual = scan(trials)
    assert actual == expected
    split = n//2
    powers = range(split*width, length+2)
    best, ties, counts = census(alphabet, n, split, powers, sign)
    assert best == (min(actual), actual[min(actual)][1]) and ties == 1
    assert counts == [sum(x < 1 << p for x in actual) for p in powers]
    print("width", width, "blocks", n, "hits", len(actual), "min", *best)


def rivals(z, k, budget, sign):
    """All odd starts reaching z with k odd inputs in at most budget steps."""
    if not k:
        yield z, ()
        return
    for s in range(1, budget-k+2):
        z *= 2
        y, rem = divmod(z-sign, 3)
        if rem == 0:
            assert y > 0 and y & 1
            for start, word in rivals(y, k-1, budget-s, sign):
                yield start, word+(s,)


def direct_word(gaps, sign):
    # Fix parity incl. endpoint by testing actual trajectories at each bit.
    pattern = digits(gaps)+'1'
    x = 0
    for i, bit in enumerate(pattern):
        if str(walk(x, i, sign)[1] % 2) != bit:
            x += 2**i
    w, z = walk(x, len(pattern)-1, sign)
    assert w == pattern[:-1] and z % 2
    hits = list(rivals(z, len(gaps), len(w)-1, sign))
    for y, other in hits:
        assert walk(y, sum(other), sign) == (digits(other), z)
    return x, z, hits


def test_graph(sign):
    # Every distinct 15-gap window, including windows across all 49 joins.
    windows = {(u+v)[i:i+15] for u, v in product(G, repeat=2) for i in range(53)}
    for w in windows:
        assert not direct_word(w, sign)[2]
    print("15-gap windows", len(windows), "faster rivals 0")
    for gaps in ((2,)*21, (2,)*22, (G[6]+G[0])[46:86]):
        x, z, hits = direct_word(gaps, sign)
        print("gaps", len(gaps), "seed", x, "end", z, "faster rivals", len(hits))
        if len(gaps) == 21:
            assert not hits
            continue
        (hit,) = hits
        y, other = hit
        print("rival", y, ''.join(map(str, other)))
        assert sum(other) == sum(gaps)-1
        # Compare every positive-integer pair with the graph transition.
        h, c = -1, None
        for t, s in zip(gaps, other, strict=True):
            if h >= 0:
                p, q = advance(t, h, c, sign)
            x = walk(x, t, sign)[1]
            y = walk(y, s, sign)[1]
            h += t-s
            assert h >= 0
            if c is None:
                assert h == 0 and sign*(y-x) % 6 == 4
            else:
                assert (p, q) == (h, sign*(y-(x << h)))
            c = sign*(y-(x << h))
        assert x == y == z and h == c == 0


if __name__ == '__main__':
    small = tuple((1,)*j+(2,)+(1,)*(6-j) for j in range(7))
    for sign in (1, -1):
        print("sign", sign)
        for alphabet, n in ((small, 2), (UV, 4), (G, 1), (G, 2)):
            check_seeds(alphabet, n, sign)
        test_graph(sign)
    for x, period in [(1, 1), (5, 3), (17, 11)]:
        assert walk(x, period, -1)[1] == x
        print("mirror cycle", x, walk(x, period, -1)[0])
