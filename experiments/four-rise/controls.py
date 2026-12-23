"""Check the one-sided carry test at word boundaries and across wraparound."""

import random
from itertools import product

U64 = 1 << 64
MASK = U64 - 1


def head(x: int, q: int) -> int:
    return ((x >> q) if q >= 0 else (x << -q)) & MASK


def main() -> None:
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    rng = random.Random(20261222)
    tested = wrapped = corrected = predecessor = 0
    for n, gap in product([7, 31, 56, 59, 60, 61, 62, 63, 64, 74, 125, 203, 852],
                          [1, 2, 3, 5, 9, 17, 25, 29]):
        k = n + gap
        q = k - 64
        m = 1 << k
        bits = min(21, k + 1 - n)
        shift = 64 - bits
        # A high endpoint of each bin and a separate ring wrap.
        end = (1 << (k - bits)) - 1
        for f in sorted({2, 3, n // 2, n - 1}):
            limit = (1 << max(0, n - f - q)) + 1
            assert limit < 1 << shift
            values = [0, 1, end, m - 1, rng.randrange(m)]
            for s, c, x in product(values, values, [1, (1 << n)-1, rng.randrange(1 << n)]):
                # Construct an exact congruence. Add a multiple of the modulus
                # so that the positive lift need not be the least residue.
                z = x + ((s + c + 7*m) << f)
                top = (head(z, f+q) - head(s, q)) & MASK
                candidate = head(c, q)
                delta = (top - candidate) & MASK
                assert delta <= limit
                assert candidate >> shift in (top >> shift, ((top - limit) & MASK) >> shift)
                tested += 1
                wrapped += top < candidate
                corrected += delta > 0
                predecessor += (candidate >> shift) != (top >> shift)
    assert min(wrapped, corrected, predecessor) > 0
    print(f"{tested} carry checks, {wrapped} wraps, {corrected} positive offsets, "
          f"{predecessor} in the preceding bin.")


if __name__ == "__main__":
    main()
