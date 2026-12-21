"""Integer comparisons for the backward transfer bound. No floating point."""
from itertools import product


def read(word):
    b, p = 13, 27
    bits = 0
    nodes = []
    for a in word:
        odd = a == 'A'
        w = 2 if odd else 8
        d = ((int(odd) - b) * pow(p, -1, w)) % w
        x = b + p*d
        y, q = ((3*x-1)//2, 3*p) if odd else (9*x//8, 9*p)
        nodes.append((b, p, bits, 7*d if odd else d, 24*abs(y*p-q*b) >= p*q))
        b, p = y, q
        bits += 1 if odd else 3
    return nodes


def compare(word):
    p = read(word)
    last = -1
    latest = []
    quiet_start = []
    for i, (b, scale, bits, center, jump) in enumerate(p):
        if jump:
            last = i
        latest.append(last)
        start = max(last+1, 2)
        quiet_start.append(start)
        if start <= i:
            assert scale >= 113 and center == p[start][3]
            width = 1 << (bits-p[start][2])
            assert 3*width*(abs(7*b-center*scale)+7) < 2*scale
    seen = moved = hidden = close = 0
    for d in range(2, len(word)):
        if word[d-2:d] != 'BA':
            continue
        q = read(word[d:])
        m = 3**(d+word[:d].count('B'))
        for j, (_, _, _, _, jump) in enumerate(q):
            t = d+j
            if not jump:
                continue
            seen += 1
            hidden += not p[t][4]
            i = quiet_start[t]
            if i <= t:
                # Widest remaining quiet interval beginning at age >= 2.
                assert (1 << (p[t][2]-p[i][2])) < 2*m
            if latest[t] >= 2 and (1 << (p[t][2]-p[latest[t]][2])) >= 2*m:
                moved += 1
                close += not p[t][4]
            assert m*(1 << t) <= (3**d << p[t][2])
    return seen, moved, hidden, close


if __name__ == '__main__':
    assert __debug__
    words = [''.join(w) for w in product('AB', repeat=13)]
    words += ['B' * b + 'A' * 150 for b in (1, 3, 11, 27)]
    words += [w*30 for w in ('AAB', 'BA', 'BAABB', 'ABBABBA', 'AB'*9+'B')]
    results = [compare(word) for word in words]
    seen, moved, hidden, close = map(sum, zip(*results))
    assert min(seen, moved, hidden, close) > 0
    print(f"{len(words)} words, {seen} restart jumps, {hidden} quiet at aligned date")
    print(f"{moved} pass the width test through the last original jump, "
          f"{close} of these require looking back")
