"""Small-range oracle. Advance actual integers without any residue sieve."""
from collections import defaultdict

from independent import census


def scan(sign):
    found = defaultdict(list)
    start = 1
    for limit in (1, 2046, 2047, 3585, 2**13, 2**18 + 39, 2**26):
        for seed in range(start, limit + 1):
            x, q = seed, 0
            # Starting at an odd input, read successive gaps to the next
            # odd. Finish the last gap after two evens, regardless of what
            # the next block would start with.
            while x % 2:
                odd_count = 0
                while x % 2 and x != -sign:
                    x = (3*x + sign) // 2
                    odd_count += 1
                if odd_count < 9 or x == -sign:
                    break
                x //= 2
                if x % 2 == 0:
                    break
                x = (3*x + sign) // 2
                if x % 2:
                    break
                x //= 2
                if x % 2:
                    break
                x //= 2
                q += 1
                found[q].append(seed)
        fast = census(limit, sign, 1)
        assert fast.seeds == found
        assert fast.counts == {0: limit, **{q: len(xs) for q, xs in found.items()}}
        print(sign, limit, sorted(fast.counts.items()))
        start = limit + 1
    print('two blocks or more', found[2])


if __name__ == '__main__':
    for s in (1, -1):
        scan(s)
