"""Signed W102 prefix census, independent of the programs in astra/."""
from collections import Counter
from dataclasses import dataclass, field
from itertools import combinations


@dataclass
class Census:
    keep: int
    counts: Counter = field(default_factory=Counter)
    minima: dict = field(default_factory=dict)
    seeds: dict = field(default_factory=dict)

    def add(self, q, first, step, limit):
        size = (limit - first) // step + 1
        if size <= 0:
            return
        self.counts[q] += size
        self.minima[q] = min(first, self.minima.get(q, first))
        if q >= self.keep:
            self.seeds.setdefault(q, []).extend(range(first, limit + 1, step))


def schedules(bits):
    """Stars and bars. Distribute bits - 13*q among q runs and unused bits."""
    for q in range(bits // 13 + 1):
        for bars in combinations(range(bits - 12*q), q):
            yield tuple(8 + b - a - 1 for a, b in zip((-1,) + bars, bars))


def representative(word, sign):
    """Invert the affine parity steps modulo 2^len(word), terminal value 0."""
    modulus = 1 << len(word)
    inv = pow(3, -1, modulus)
    x = 0
    for bit in reversed(word):
        x *= 2
        if bit == 'O':
            x = (x - sign) * inv
        x %= modulus
    return x or modulus


def step(x, sign):
    return (3*x + sign) // 2 if x & 1 else x // 2


def blocks(x, sign):
    """Literal forward parsing. Yield L and endpoint at each full boundary."""
    while True:
        run = 0
        while x & 1:
            if sign == -1 and x == 1:  # constant odd tail has no EOEE
                return
            run += 1
            x = step(x, sign)
        if run < 9:
            return
        for parity in (0, 1, 0, 0):
            if x % 2 != parity:
                return
            x = step(x, sign)
        yield run - 1, x


def census(limit, sign, keep):
    """Retain individual seeds only from depth keep (small enough to list)."""
    assert sign in (-1, 1) and limit >= 1
    bits = (limit - 1).bit_length()
    result = Census(keep)
    for lengths in schedules(bits):
        word = ''.join('O' * (L + 1) + 'EOEE' for L in lengths)
        q, d = len(lengths), len(word)
        result.add(q, representative(word, sign), 1 << d, limit)

        # Charge a longer schedule at its first boundary beyond 'bits'.
        # For p+4 > bits-d, at least bits-d-3 more odd letters are needed.
        # Use only as many as fit. At most three bits are left undetermined.
        remaining = bits - d
        needed = min(remaining, max(9, remaining - 3))
        test = word + 'O' * needed
        for seed in range(representative(test, sign), limit + 1, 1 << len(test)):
            parsed = list(blocks(seed, sign))
            assert tuple(L for L, _ in parsed[:q]) == lengths
            if len(parsed) > q:
                assert d + parsed[q][0] + 5 > bits
            for depth in range(q + 1, len(parsed) + 1):
                result.add(depth, seed, 1 << bits, limit)
    for q, values in result.seeds.items():
        values.sort()
        assert len(values) == len(set(values)) == result.counts[q]
    return result


def rows(seeds, sign):
    for seed in seeds:
        path = list(blocks(seed, sign))
        yield seed, [L for L, _ in path], path[-1][1]


if __name__ == '__main__':
    for sign in (1, -1):
        result = census(2**76, sign, 6)
        print('sign', sign)
        print(sorted(result.counts.items()))
        print(sorted(result.minima.items()))
        for row in rows(result.seeds[6], sign):
            print(*row)
