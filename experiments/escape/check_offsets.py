"""Finite identities underlying the offset test. No escape hypothesis required."""

from fractions import Fraction as Q


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def check_offsets(x, n):
    # Score for the suffix from each date i through the common horizon n.
    states = [x]
    for _ in range(n):
        states.append(step(states[-1]))
    y = states[-1]
    odds = 0
    scores = []
    for i in range(n, -1, -1):
        odds += i < n and states[i] % 2
        scores.append(Q(3**odds, 2 ** (n - i) * y))
    scores.reverse()
    for i in range(n):
        a, b = states[i], states[i + 1]
        s, t = scores[i], scores[i + 1]
        assert (4 * b + 1) * t == (4 * a + 1) * s + s
        assert (a + 1) * s <= (b + 1) * t
    forward = sum(scores[:-1])
    assert forward == 4 + Q(1, y) - (4 * x + 1) * scores[0]
    for k in (1, 2, 7, 31):
        u = x << k
        ancestor = Q(3**odds, 2 ** (n + k) * y)
        assert ancestor * 2**k == scores[0]
        assert forward + (scores[0] - ancestor) == 4 + Q(1, y) - (4 * u + 1) * ancestor


def first_index(threshold):
    error, j = Q(552), 0
    while error >= threshold:
        j += 1
        error *= Q(75, 128)
    assert error < threshold <= error * Q(128, 75)
    return j


if __name__ == "__main__":
    for start in range(1, 2049):
        check_offsets(start, 32)
    print("65,536 transitions and 8,192 even-ancestor identities passed.")
    for bound, old, new in [(1, 357, 11), (2**20, 383, 36), (2**71, 449, 102)]:
        assert first_index(Q(1, (1 << 266) * bound)) == old
        assert first_index(Q(4, bound + 1)) == new
        print(f"B = {bound}, first possible index from error alone {old} -> {new}")
