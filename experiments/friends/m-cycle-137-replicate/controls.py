"""Literal shortcut-map controls for the sign and the small search cases."""
from subprocess import check_output

from proof import HERE, pairs, window


def mirror(start, expected):
    # For 3n-1 the odd fixed point is +1. A return has P/K < log_2(3),
    # and the cycles through 5 and 17 also defeat the verification premise.
    orbit = []
    x = start
    while x not in orbit:
        assert len(orbit) < expected[0]
        orbit.append(x)
        x = (3*x - 1)//2 if x % 2 else x//2
    assert x == start
    p = len(orbit)
    k = sum(y % 2 for y in orbit)
    m = sum(y % 2 and orbit[i-1] % 2 == 0 for i, y in enumerate(orbit))
    assert (p, k, m) == expected and 2**p < 3**k
    print("mirror", orbit, (p, k, m))


def literal(n):
    maxima = [0] * 4
    counts = [0] * 3
    sums = [0] * 3
    squares = [0] * 3
    for start in range(1, 1 << n, 2):
        x, total = start, 0
        for r in range(1, 6):
            while x % 2:
                x = (3*x + 1)//2
                total += 1
            if r >= 2 and total > maxima[r-2]:
                maxima[r-2] = total
            if r >= 3 and total > n:
                counts[r-3] += 1
                sums[r-3] += start
                squares[r-3] += start*start
            while x % 2 == 0:
                x //= 2
    return maxima, counts, sums, squares


def check(n):
    maxima, counts, sums, squares = literal(n)
    # The triple join needs H >= 2. Keep N=1 as a literal baseline only.
    if n >= 2:
        output = check_output([HERE / "pair", str(n)], text=True)
        (key, result), = pairs(output.splitlines())
        assert key == (2, n) and result.maximum == maxima[0]
        for i, r in enumerate((3, 4, 5)):
            output = check_output([HERE / "windows", str(r), str(n), "0"], text=True)
            key, result = window(output)
            assert key == (r, n) and result.steps == 0
            assert result.maximum == maxima[r-2] and result.hits == counts[i]
            assert result.checksum == sums[i] % 2**64
            assert result.squares == squares[i] % 2**64
    print(n, maxima, counts)


if __name__ == "__main__":
    mirror(1, (1, 1, 0))
    mirror(5, (3, 2, 1))
    mirror(17, (11, 7, 2))
    for bits in range(1, 23):
        check(bits)
