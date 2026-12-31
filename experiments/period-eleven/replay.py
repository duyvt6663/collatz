"""Exact checks of the finite identities, with no asymptotic estimates."""


def advance(x, length):
    k = 0
    for _ in range(length):
        k += x & 1
        x = (3 * x + 1) >> 1 if x & 1 else x >> 1
    return x, k


def tau(x, bound):
    for t in range(bound + 1):
        if x == 1:
            return t
        x = (3 * x + 1) // 2 if x % 2 else x // 2
    return None


def probes(r, s):
    assert 1 <= s <= r and (r - s) % 11 == 0
    return tuple(
        14 * ((r - s) // 11) + a * s // 100000 for a in (100000, 123662, 200000, 249848)
    )


def check_wins():
    assert probes(16, 16) == (16, 19, 32, 39)
    assert probes(16, 5) == (19, 20, 24, 26)
    examples = [
        (
            16,
            198471430405390684925067977300998124132392630338121084470305922065912447236246,
            1202,
            (1170, 1647, 1647, 1170),
        ),
        (
            5,
            218611881100735267806855438567170535782447651469865674900949237653070644592600,
            1251,
            (1219, 1839, 1839, 1219),
        ),
    ]
    for width, u, center, expected in examples:
        assert 2**256 <= u < 2**257
        assert tau((u << 32) - 17, 1280) == center
        times = tuple(tau(3**j * u, 2000) for j in probes(16, width))
        assert times == expected
        assert tuple(t > 1280 for t in times) == (False, True, True, False)
        print(f"r=16, s={width}, deadline 1280, center {center}, probes {times}")


def check_collisions():
    for s in range(1, 501):
        for k in range(101):
            r = s + 11 * k
            full, other = probes(r, r), probes(r, s)
            assert (full[2] == other[3]) == (0 <= 49848 * s - 800000 * k < 100000)
            assert (full[1] == other[0]) == (0 <= 23662 * s - 39718 * k < 100000)
    for n in (1, 11, 10**60 + 3):
        assert probes(168541 * n, 100000 * n)[3] == 2 * 168541 * n
    print("Both collision tests agree on 50500 pairs of widths")


def check_pins():
    for t in range(256):
        assert advance(113 + 128 * t, 7) == advance(96 + 128 * t, 7) == (8 + 9 * t, 2)
    for n in (1, 2, 3, 4, 7):
        r = 154 * n
        for s, h, j in ((77 * n, 88 * n, 252 * n), (154 * n, 176 * n, 308 * n)):
            assert probes(r, s)[2] == j
            slope = 3**j
            residue = (113 * pow(slope, -1, 128)) % 128
            # Small representatives, then both ends of the actual octave.
            height = r * r - h
            for v in (
                residue,
                128 + residue,
                (1 << height) + residue,
                (2 << height) - 128 + residue,
            ):
                u = v << h
                w = slope * v
                assert w % 128 == 113
                assert advance((u << (2 * r)) - 17, 2 * r + h) == (w - 17, j)
                assert advance(slope * u, h) == (w, 0)
                assert advance(w, 7) == advance(w - 17, 7) == (8 + 9 * (w // 128), 2)
    print("Seven-step identity on 256 lifts and 40 paired-state tests passed")


def ranks(r, m, w):
    """Nine odd counts for the spread test. Only m low bits are needed."""
    if not (r > 0 and 0 <= m <= r * r and 0 <= w < 1 << m):
        raise ValueError("invalid height or word")
    # Nearest r-11*k to r/2. Round k upward at a tie.
    s = r - 11 * min((r + 11) // 22, (r - 1) // 11)
    offset, j = advance(-17, 2 * r)
    full = probes(r, r)
    half = probes(r, s)
    arms = (
        (full[0], 0),
        (half[0], 0),
        (full[1], 0),
        (half[1], 0),
        (j, offset),
        (half[2], 0),
        (half[3], 0),
        (full[2], 0),
        (full[3], 0),
    )
    modulus = 1 << m
    return tuple(advance((pow(3, e, modulus) * w + f) % modulus, m)[1] for e, f in arms)


def spread_ok(r, m, w):
    counts = ranks(r, m, w)
    return 2_000_000 * (max(counts) - min(counts)) <= 3 * r


def check_words():
    # The nine adjusted ranks depend only on the exposed residue.
    for r in (22, 44, 66, 88):
        s = r // 2
        offset0, j = advance(-17, 2 * r)
        assert (offset0, j) == (-17, 14 * (r // 11))
        arms = [(i, 0) for t in (r, s) for i in probes(r, t)] + [(j, offset0)]
        for m in (1, 7, 19, 35):
            for x in (0, 1, (1 << m) - 1, 113 % (1 << m)):
                calculated = ranks(r, m, x)
                assert calculated == tuple(
                    advance(3 ** arms[i][0] * x + arms[i][1], m)[1]
                    for i in (0, 4, 1, 5, 8, 6, 7, 2, 3)
                )
                assert spread_ok(r, m, x) == (len(set(calculated)) == 1)
                for e, offset in arms:
                    low, k = advance(3**e * x + offset, m)
                    for z in (1 << (r * r - m), (2 << (r * r - m)) - 1):
                        u = (z << m) + x
                        assert advance(3**e * u + offset, m) == (
                            3 ** (e + k) * z + low,
                            k,
                        )
    for r in (12, 16, 21, 33, 111, 132):
        s = min(range(r, 0, -11), key=lambda t: (abs(2 * t - r), t))
        w = 201
        assert ranks(r, 8, w)[1] == advance(3 ** probes(r, s)[0] * w, 8)[1]
    print("Nine-arm affine lifts passed at both octave endpoints")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_wins()
    check_collisions()
    check_pins()
    check_words()
