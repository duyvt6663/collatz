"""Exact certificates for the two 26-step words and the signed Boolean identity."""

from itertools import product


def lift(base, i):
    state = 3**i * (base + 1) - 1
    slope = (2**26) * 3**i
    tag = i
    for _ in range(26):
        assert slope % 2 == 0
        odd = state % 2
        tag += odd
        state = (3**odd * state + odd) // 2
        slope = 3**odd * slope // 2
    assert slope == 3**tag
    return state, slope


rows = ((1, 1, 0, 0, 1), (0, 0, 1, 1, 0))
for base, row in zip((36937034, 36937033), rows):
    for i, high in enumerate(row):
        assert lift(base, i) == (3**high * 877523 + 2 * high, 3**(13 + high))

for bits in product((0, 1), repeat=2):
    labels = [tuple(bits[i] for i in row) for row in rows]
    hits = [word == (0, 0, 1, 1, 0) for word in labels]
    assert hits == [word[::2] == (0, 1, 0) for word in labels]
    assert sum(hits) <= 1
    assert hits[0] - hits[1] == bits[0] - bits[1]
print("Verified 10 affine lifts and 4 assignments of the two remaining bits.")
