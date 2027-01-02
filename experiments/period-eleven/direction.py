"""Exact finite checks for the oriented affine chain. Python 3.10+, no dependencies.

The deadline bits below do not classify any integer as a permanent failure.
"""

from itertools import product


def step(x):
    return (3*x + 1)//2 if x % 2 else x//2


def chain(v, length):
    x = 3*v+2
    yield x
    for _ in range(length):
        x = 9*x-1
        yield x


def tag(x, j, t):
    b = 2*j+1
    for _ in range(t):
        b += x % 2
        x = step(x)
    return b, x


def arrival(x, t):
    for i in range(t+1):
        if x == 1:
            return i
        x = step(x)
    return None


def width(p):
    d = 1
    while d**3 < p:
        d += 1
    return d


def passes(v, extended=False):
    """Section 6. The optional version also checks the full integer intervals."""
    if v < 2:
        raise ValueError("v must be at least 2")
    p = v.bit_length()-1
    d = width(p)
    xs = list(chain(v, 2*d))
    if arrival(xs[0], 5*p) is None:
        return False
    if any(arrival(x, 5*p) is not None for x in xs[1:]):
        return False
    if not extended:
        return True
    target = tag(xs[1], 1, p//2)
    for j, x in enumerate(xs[1:], 1):
        # floor(2**(j/1000)) by integer comparison.
        width_j = 0
        if j >= d:
            width_j = 1
            while (width_j+1)**1000 <= 2**j:
                width_j += 1
        for w in range(-width_j, width_j+1):
            if tag(x+w, j, p//2) != target:
                return False
    return True


def lifts():
    count = 0
    for t in range(1, 11):
        for v in range(2**t):
            xs = list(chain(v, 5))
            assert xs[1:] == list(chain(9*v+5, 4))
            for j, x in enumerate(xs):
                assert 8*x == 3**(2*j+1)*(8*v+5)+1
                for w in (-1, 0, 1):
                    r, z = tag(x+w, j, t)
                    y = x + 3**(2*j+1)*2**t
                    assert tag(y+w, j, t) == (r, z+3**r)
                    count += 1
    print("Lifted ranks and states", count)


def last_change():
    count = 0
    for b in range(1, 14):
        for middle in product((0, 1), repeat=b-1):
            bits = (1,) + middle + (0,)
            hits = [k for k in range(1, b+1) if bits[b-k:] == (1,) + (0,)*k]
            assert len(hits) == 1
            count += 1
    print("Unique last transitions", count)


def split_weights():
    for t in (11, 16):
        total = gap_return = neg = 0
        for v in range(2**t):
            a, b, c = [tag(x, j, t) for j, x in enumerate(chain(v, 2))]
            neg += max(a[0]-b[0], 0)
            if a == c and a[0] != b[0]:
                total += 1
                gap_return += abs(a[0]-b[0])
                if t == 11:
                    assert (v, a, b) == (911, (7, 974), (8, 2921))
        assert (total, gap_return, neg) == {11: (1, 1, 506), 16: (171, 387, 23834)}[t]
        print("Depth", t, "outer mergers with nonzero middle gap", total,
              "gap sum", gap_return, "negative part over all words", neg)


def check_cut():
    # Synthetic rank walks with actual step sizes. The final tags below are
    # arbitrary two-color cuts. No eventual colors are inferred.
    count = 0
    for t in range(1, 7):
        paths = []
        for bits in product((0, 1), repeat=t):
            heights = [0]
            for bit in bits:
                heights.append(heights[-1]+bit)
            paths.append(heights)
        for a, b in product(paths, repeat=2):
            for initial in (2, 4, 6):
                if b[-1]+initial < a[-1]:
                    assert any(x == y+initial for x, y in zip(a, b))
                count += 1
    print("Rank crossing checks", count)


def children(d, c):
    """One lift with each possible parity of the lower-rank state."""
    for bit in (0, 1):
        other = (bit+c) % 2
        gap = d + other - bit
        if gap == -1:
            assert d == 0 and bit == 1 and other == 0
            yield 1, (1-3*c)//2
        else:
            shift = (3**other*c + other - 3**gap*bit)//2
            yield gap, abs(shift) if gap == 0 else shift


def certificate():
    # Drop paths at first exit. Count only later increases on retained paths.
    live = {(2, -1): 1}
    total = 2
    graph = {}
    for t in range(200):
        nxt = {}
        for (d, c), count in live.items():
            if d == 0 and c % 2:
                total += count
            if (d, c) not in graph:
                graph[d, c] = [h for h in children(d, c)
                               if h != (0, 0) and h[0] <= 9 and abs(h[1]) <= 3600]
            for child in graph[d, c]:
                nxt[child] = nxt.get(child, 0) + count
        total *= 2
        live = nxt
        if t+1 in (11, 16):
            literal = 0
            for v in range(2**(t+1)):
                x = 3*v+2
                literal += abs(tag(9*x-1, 1, t+1)[0] - tag(x, 0, t+1)[0])
            assert total <= literal
    assert total == 8083804587511044117564286266168668614475676274147660931734450
    assert 100*total > 503*2**200
    print("Retained increment numerator over 2^200", total)

    # Independent backward calculation. Lift actual integers instead of
    # applying the offset formula, and accumulate future increments.
    check = {}
    for d, c in graph:
        edges = []
        for x in (10000, 10001):
            y = 3**d*x + c
            rank = d + y % 2 - x % 2
            a, b = step(x), step(y)
            if rank < 0:
                a, b, rank = b, a, -rank
            shift = b - 3**rank*a
            h = (rank, abs(shift) if rank == 0 else shift)
            if h != (0, 0) and h[0] <= 9 and abs(h[1]) <= 3600:
                edges.append(h)
        assert edges == graph[d, c]
        check[d, c] = edges
    future = {}
    for t in range(1, 201):
        prev = future
        future = {}
        for key, edges in check.items():
            inc = (1 << t) if key[0] == 0 and key[1] % 2 else 0
            for e in edges:
                inc += prev.get(e, 0)
            future[key] = inc
    assert (2 << 200) + future[2, -1] == total
    print("Backward calculation matched on", len(check), "reachable states")


def examples():
    xs = list(chain(1025, 6))
    times = [arrival(x, 1000) for x in xs]
    assert times == [26, 61, 145, 145, 137, 137, 175]
    assert passes(1025) and not passes(1025, extended=True)
    print("v = 1025, first arrivals", times)
    for p in (8, 10, 12):
        ordinary = long_run = strong = 0
        for v in range(2**p, 2**(p+1)):
            x = 3*v+2
            pair = arrival(x, 5*p) is not None and arrival(9*x-1, 5*p) is None
            q = passes(v)
            qp = passes(v, extended=True)
            assert int(qp) <= int(q) <= int(pair)
            ordinary += pair
            long_run += q
            strong += qp
        print("Octave", p, "deadline pair, Q and Q+", ordinary, long_run, strong)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    lifts()
    last_change()
    split_weights()
    check_cut()
    examples()
    certificate()
