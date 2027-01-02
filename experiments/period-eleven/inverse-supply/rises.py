"""Construct one binary progression per opening length. Standard Python >= 3.8."""


def parameters(b):
    assert b >= 23
    h, r = divmod(b - 2, 3)
    return h, (5, 7, 10)[r]


def word(b, blocks=None):
    h, d = parameters(b)
    extra = blocks is not None
    B = (8 if extra else 4) * (h + 2)
    t = h
    c = (d - 1) * 3**t
    bits = [1] * b

    # The discrepancy alone decides the other parity.
    def take(u):
        nonlocal t, c
        v = (u + c) % 2
        t += u - v
        assert t >= 0
        n = 3**u * c + 1 - u - 3**t * (1 - v)
        assert n % 2 == 0
        c = n // 2
        bits.append(u)

    take(0)
    take(1)
    assert 1 <= t <= h + 1 and c > 0
    if extra:
        assert b >= 50 and len(blocks) == (h - 11) // 3
        tail = "1" * 9 + "".join(blocks)
        assert all(s in ("110", "101", "011", "111") for s in blocks)
        for bit in tail:
            take((int(bit) + c) % 2)
            assert 1 <= t <= 2 * h and 0 < c < 2**B
        assert len(bits) - b <= h
    while t:
        old, i = t, len(bits)
        assert 0 < c < 2**B
        while c % 2 == 0 and c > 3**t:
            take(0)
        while c % 2 == 0:
            take(1)
        take(0)
        assert t == old - 1 and len(bits) - i <= 2 * B + 1
    assert 0 < c < 2**B
    blocks = 0
    while c:
        w, i = c, len(bits)
        if w % 2 == 0:
            take(0)
        else:
            D = (3 * w + 1) // 2
            k = (D & -D).bit_length() - 1
            take(1)
            for _ in range(k + 1):
                take(0)
            assert 2 ** (k + 2) * c == 3 * w + 1 - 2 ** (k + 1)
        blocks += 1
        assert t == 0 and 0 <= 4 * c <= 3 * w
        assert blocks <= 3 * B and len(bits) - i <= B + 2
    if extra:
        assert len(bits) <= b + h + 2 * h * (2 * B + 1) + 3 * B * (B + 2)
        assert len(bits) <= 34 * b * b
    else:
        assert len(bits) <= b + 2 + (h + 1) * (2 * B + 1) + 3 * B * (B + 2)
        assert len(bits) <= 17 * b * b
    return bits


def residue(bits):
    slope, offset = 1, 0
    for i, bit in enumerate(bits):
        if bit:
            slope *= 3
            offset = 3 * offset + (1 << i)
    M = 1 << len(bits)
    return (-offset * pow(slope, -1, M)) % M


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def replay(b, bits, p, blocks=None):
    h, d = parameters(b)
    j = len(bits)
    assert (p + 1) % (1 << (b + 1)) == 1 << b
    assert p > 20 and 128 * j <= p
    assert (2 * p + 1) ** 3 < 9 * p**3
    inputs = (p, 2 * p, 2 * p + 1, 2 * p - 3)
    states = [p] + [step(z) for z in inputs[1:]]
    ranks = [0] + [z % 2 for z in inputs[1:]]
    bound_num, bound_den = 3 ** (b + 1), 8 * d * 3**h * 2**b
    if blocks is not None:
        bound_den += 8 * 2**(h + b)
        tail = "1" * 9 + "".join(blocks)
    assert b < 48 or bound_num > bound_den
    slope = 1
    for i, bit in enumerate(bits, 1):
        assert states[0] % 2 == bit
        assert (states[0], ranks[0]) != (states[-1], ranks[-1])
        if blocks is not None and b + 2 < i <= b + 2 + len(tail):
            assert states[-1] % 2 == int(tail[i - b - 3])
        for r in range(4):
            ranks[r] += states[r] % 2
            states[r] = step(states[r])
        slope *= 3**bit
        assert slope > 1 << i
        if i >= b:
            assert slope * bound_den >= (1 << i) * bound_num
        assert 1000 * (states[0] << i) <= 1003 * p * slope
        if i >= b + 2:
            assert len(set(states[:3])) == len(set(ranks[:3])) == 1
    assert len(set(states)) == len(set(ranks)) == 1
    phi_num = ((states[0] + 1) << j) - slope * (p + 1)
    assert 0 < phi_num * bound_num <= (j - b) * slope * bound_den
    return states[0], ranks[0], phi_num, slope


def main():
    total = 0
    for b in range(23, 201):
        bits = word(b)
        j = len(bits)
        p = residue(bits)
        y, rank, phi, slope = replay(b, bits, p)
        assert replay(b, bits, p + (1 << j)) == (y + slope, rank, phi, slope)
        total += j
        if b in (23, 44, 48, 100, 200):
            print("b", b, "j", j, "rank", rank, "p", p, "endpoint", y)
    print("178 classes, two lifts each, total word length", total)

    from itertools import product

    alphabet = ("110", "101", "011", "111")
    count, total = 0, 0
    for b in (50, 51, 52, 53, 62, 71, 100, 200):
        h, _ = parameters(b)
        m = (h - 11) // 3
        families = (product(alphabet, repeat=m) if m <= 4
                    else [tuple(alphabet[(r + i) % 4] for i in range(m))
                          for r in range(4)])
        seen = set()
        for blocks in families:
            bits = word(b, blocks)
            j = len(bits)
            p = residue(bits)
            prefix = p % (1 << (b + 11 + 3 * m))
            assert prefix not in seen
            seen.add(prefix)
            y, rank, phi, slope = replay(b, bits, p, blocks)
            assert replay(b, bits, p + (1 << j), blocks) == (
                y + slope, rank, phi, slope)
            total += j
        assert len(seen) == (4**m if m <= 4 else 4)
        count += len(seen)
    print("Block variant:", count, "classes, two lifts each, total word length", total)


if __name__ == "__main__":
    main()
