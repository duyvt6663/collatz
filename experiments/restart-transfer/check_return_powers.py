"""Exact checks for the inverse crossing operator and its two clocks."""
from collections import Counter, defaultdict
from itertools import product

NUM = 630929
DEN = 10**6
LENGTH = 6
ODDS = 4


def alphabet(length, num=NUM, den=DEN):
    for t in range(1, length+1):
        for bs in product((0, 1), repeat=t):
            k = 0
            for i, b in enumerate(bs, 1):
                k += b
                if den*k > num*i:
                    if i == t:
                        yield bs
                    break


def clock_check():
    for num, den in ((NUM, DEN), (2, 3), (3, 5), (63, 125), (74, 100)):
        for bs in alphabet(13, num, den):
            k = sum(bs)
            z = len(bs)-k
            assert k == num*z//(den-num)+1
            assert bs[-1] == 1
            for i in range(1, len(bs)+1):
                assert den*sum(bs[-i:]) > num*i
            if (num, den) == (2, 3):
                assert k == 2*z+1


def record(words, sign):
    bits = sum(words, ())
    k, t = sum(bits), len(bits)
    numerator = 0
    for i, bit in enumerate(reversed(bits)):
        if bit:
            numerator = 3*numerator+sign*2**i
    # For each terminal trit the root is one class through k+1 trits.
    mod = 3**(k+1)
    labels = tuple((numerator+3**k*j)*pow(2**t, -1, mod) % mod
                   for j in range(3))
    for j, y in enumerate(labels):
        v = y + mod
        for bit in bits:
            v *= 2
            if bit:
                assert (v-sign) % 3 == 0
                v = (v-sign)//3
        assert v % 3 == j
        for bit in reversed(bits):
            assert v % 2 == bit
            v = (3*v+sign)//2 if bit else v//2
        assert v == y+mod
    return (k, t), words[0], labels, numerator


def multiplicities(rows):
    groups = defaultdict(list)
    for (k, t), _, labels, num in rows:
        assert all(y % 3**k == labels[0] % 3**k for y in labels)
        groups[k, t, labels[0] % 3**k].append(num)
    for (k, t, y), nums in groups.items():
        lifts = [(2**t*y-b)//3**k for b in nums]
        assert all((2**t*y-b) % 3**k == 0 for b in nums)
        assert len(set(lifts)) == len(lifts)
        assert max(lifts)-min(lifts) == (max(nums)-min(nums))//3**k
    return max(map(len, groups.values()))


def gram(rows, r):
    # Common denominator 4^(LENGTH*r) * 3^(ODDS*r+1).
    all_pairs = Counter()
    different = Counter()
    for ((k, t), u, xs, _), ((l, s), v, ys, _) in product(rows, repeat=2):
        mod = 3**(1+min(k, l))
        weight = 3**(min(k, l)+ODDS*r) * 2**(2*LENGTH*r-t-s)
        for a, x in enumerate(xs):
            for b, y in enumerate(ys):
                if (x-y) % mod:
                    continue
                key = k, t, l, s, a, b
                all_pairs[key] += weight
                if u != v:
                    different[key] += weight
    for (k, t, l, s, a, b), val in all_pairs.items():
        assert all_pairs[l, s, k, t, b, a] == val
    # Each one-clock diagonal Gram matrix has constant row sum.
    for k, t in {m for m, *_ in rows}:
        assert len({sum(all_pairs[k, t, k, t, a, b] for b in range(3))
                    for a in range(3)}) == 1
    return all_pairs, different


def advance(previous, probs):
    result = Counter()
    for (k, t, l, s, a, b), val in previous.items():
        for (i, j), w in probs.items():
            result[k+i, t+j, l+i, s+j, a, b] += val*w
    return result


def brute(words, matrix, sign):
    # A separate evaluation of the full depth-two square on every root.
    f, g = (5, -2, 1), (-1, 7, 3)
    target = sum(val*f[a]*g[b] for (*_, a, b), val in matrix.items())
    records = [sum(pair, ()) for pair in product(words, repeat=2)]
    total = 0
    for y in range(3**(2*ODDS+1)):
        u = v = 0
        for bits in records:
            x = y
            for bit in bits:
                x *= 2
                if bit:
                    if (x-sign) % 3:
                        break
                    x = (x-sign)//3
            else:
                w = 3**sum(bits)*2**(2*LENGTH-len(bits))
                u += w*f[x % 3]
                v += w*g[x % 3]
        total += u*v
    assert total == target


def check(sign):
    words = list(alphabet(LENGTH))
    assert max(map(sum, words)) == ODDS
    weights = Counter()
    for w in words:
        # Squared cylinder probability, without normalizing after truncation.
        weights[sum(w), len(w)] += 3**(sum(w)+ODDS)*4**(LENGTH-len(w))
    assert 0 < sum(weights.values()) < 4**LENGTH * 3**ODDS
    previous = Counter({(0, 0, 0, 0, i, i): 1 for i in range(3)})
    nterms = nwords = mx = 0
    for r in range(1, 4):
        rows = [record(ws, sign) for ws in product(words, repeat=r)]
        mx = max(mx, multiplicities(rows))
        full, split = gram(rows, r)
        assert split
        assert full == split + advance(previous, weights)
        if r == 2:
            brute(words, full, sign)
        previous = full
        nterms += len(full)
        nwords += len(rows)
    print(f"sign {sign:+}, {nwords} histories, {nterms} nonzero Gram entries, "
          f"maximum multiplicity {mx}, {3**(2*ODDS+1)} direct roots")
    return previous


if __name__ == "__main__":
    clock_check()
    plus = check(1)
    minus = check(-1)
    for (k, t, l, s, a, b), count in plus.items():
        assert count == minus[k, t, l, s, -a % 3, -b % 3]
    assert [(3*x-1)//2 if x % 2 else x//2 for x in (5, 7, 10)] == [7, 10, 5]
