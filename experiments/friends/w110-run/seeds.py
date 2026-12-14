"""Forward binary lifting and a 5+7 split for W110. No imports from Astra."""
from bisect import bisect_left, bisect_right

X = (1,)*3 + (2,)*4
Y = (1,)*4 + (2,)*7
G = tuple(X*i + Y + X*(6-i) for i in range(7))
UV = ((1, 1, 2), (1, 2, 1))
POWERS = (973, 974, 975, 980, 990, 1009)


def bits(word):
    return tuple(int(j == 0) for gap in word for j in range(gap))


def step(x, sign=1):
    return (3*x + sign)//2 if x & 1 else x//2


def follow(x, word, sign=1, endpoint=True):
    for digit in bits(word):
        assert x & 1 == digit
        x = step(x, sign)
    assert not endpoint or x & 1
    return x


def lift(seed, image, slope, place, pattern, sign):
    """Append input parities using one new seed bit per step."""
    for bit in pattern:
        if image & 1 != bit:
            seed += place
            image += slope
        image = step(image, sign)
        if bit:
            slope *= 3
        place *= 2
    return seed, image, slope, place


def rows(alphabet, depth, sign=1, endpoint=False):
    patterns = [bits(w) for w in alphabet]
    assert len({(len(p), sum(p)) for p in patterns}) == 1
    assert len(set(patterns)) == len(patterns)

    def grow(n, label, seed, image, slope, place):
        if n == 0:
            if endpoint and image % 2 == 0:
                seed += place
                image += slope
            yield seed, image, label
            return
        for i, p in enumerate(patterns):
            yield from grow(n-1, label+str(i),
                            *lift(seed, image, slope, place, p, sign))
    yield from grow(depth, '', 0, 0, 1, 1)


def census(alphabet, n, split, powers, sign=1):
    """Return minimum (seed, label), its multiplicity and strict counts."""
    w = sum(alphabet[0])
    base = 1 << (w*split)
    modulus = 2 << (w*(n-split))
    inv = pow(3, -len(alphabet[0])*split, modulus)
    # seed = r + base*k, midpoint = b + 3^(odd prefix count)*k.
    # The prefix table is sorted by b/slope, breaking ties by r.
    prefixes = sorted((b*inv % modulus, r, label)
                      for r, b, label in rows(alphabet, split, sign))
    keys = [p[0] for p in prefixes]
    assert len(keys) == len(alphabet)**split
    widths = [1 << (p-w*split) for p in powers]
    assert all(1 <= width <= modulus for width in widths)
    counts = [0]*len(widths)
    best, ties, visited = (base*modulus, ''), 0, 0
    for u, _, suffix in rows(alphabet, n-split, sign, endpoint=True):
        visited += 1
        target = u*inv % modulus
        end = bisect_right(keys, target)
        # Cyclic predecessor gives the smallest high digits for this suffix.
        z, r, label = prefixes[bisect_left(keys, keys[end-1])]
        x = r + base*((target-z) % modulus)
        if x < best[0]:
            best, ties = (x, label+suffix), 1
        elif x == best[0]:
            ties += 1
        for i, width in enumerate(widths):
            lo = target-width
            counts[i] += end-bisect_right(keys, lo % modulus)
            if lo < 0:
                counts[i] += len(keys)
    assert visited == len(alphabet)**(n-split)
    x, label = best
    follow(x, sum((alphabet[int(letter)] for letter in label), ()), sign)
    return best, ties, counts


def main():
    for n in (1, 2, 3, 4, 5, 6, 8, 10, 12):
        split = (n-1)//2
        powers = POWERS if n == 12 else [84*n+1]
        (x, word), ties, counts = census(G, n, split, powers)
        assert ties == 1 and counts[-1] == 7**n
        print(n, x.bit_length()-1, word)
    print(x)
    print("all pairs", 7**n)
    for j, count in zip(powers, counts):
        print(j, count)
    print("minimum multiplicity", ties, "contains 60", "60" in word)


if __name__ == '__main__':
    main()
