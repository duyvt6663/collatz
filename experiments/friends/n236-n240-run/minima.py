"""N237 small unfiltered search using full integer affine maps throughout."""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

identity = (0, 1, 0)


def append(left, right):
    # A triple (n,m,c) acts as (m*x+c)/2^n, kept over Z until the final solve.
    i, m, c = left
    j, p, d = right
    return i+j, m*p, c*p+(d << i)


def word_map(word):
    acc = identity
    for bit in word:
        acc = append(acc, (1, 3, 1) if bit == "1" else (1, 1, 0))
    return acc


def search(a, expected):
    modulus = 1 << (528*a)
    best, total, ties = modulus, 0, 0
    inverses = {}
    for mask in range(1 << a):
        w = format(mask, f"0{a}b")
        if any(3**w[:j].count("1") <= 1 << j for j in range(1, a+1)):
            continue
        for i in range(1, a):
            u, v = w[:i], w[i:]
            U, V = word_map(u), word_map(v)
            full = left = right = identity
            for _ in range(32):
                left, right = append(left, U), append(right, V)
                full = append(full, append(left, right))
            n, m, c = full
            assert n == 528*a
            if m not in inverses:
                inverses[m] = pow(m, -1, modulus)
            x = -c*inverses[m] % modulus
            assert x > 1
            total += 1
            if x < best:
                best, winner, ties = x, (u, v), 1
            elif x == best:
                ties += 1
    assert int(expected[0]) == a and int(expected[3]) == total and ties == 1
    assert winner == tuple(expected[4:6])
    assert best.bit_length() == int(expected[6])
    assert best >> (528*a-128) == int(expected[7], 16)
    print(a, total, *winner, best.bit_length())
    return total


if __name__ == "__main__":
    rows = Path(sys.argv[1]).read_text().splitlines()
    print("unfiltered splits", sum(search(a, rows[a-2].split()) for a in range(2, 17)))
