"""Check exact marked-partition and finite-clock identities in ReferenceFlow.md.

The joint limit and asymptotic cancellation are analytic statements.
"""
from fractions import Fraction
from itertools import product


def partitions(prefix, n):
    if len(prefix) == n:
        yield prefix
        return
    for k in range(max(prefix, default=-1) + 2):
        yield from partitions(prefix + (k,), n)


def check_partitions():
    # The first two positions are the pair. The other three are probes.
    # Condition on every bit pattern at once, including joined probes.
    probs = (1, 2, 4)
    nonreference = (0, Fraction(1, 3), Fraction(2, 3))
    count = masks = 0
    for parts in partitions((), 5):
        raw = {}
        for marks in product(range(3), repeat=max(parts)+1):
            weight = 1
            for label in marks:
                weight *= probs[label]
            record = tuple(marks[i] for i in parts)
            bits = tuple(v == 0 for v in record)
            table = raw.setdefault(bits, [[0]*3 for _ in range(3)])
            table[record[0]][record[1]] += weight
        for d in raw.values():
            D = sum(d[0]) - sum(row[0] for row in d)
            for i, j in product(range(3), repeat=2):
                assert d[i][j] - d[j][i] == D*(
                    (i == 0)*nonreference[j] - nonreference[i]*(j == 0))
            masks += 1
        count += 1
    assert count == 52
    return count, masks


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def move(x, steps):
    for _ in range(steps):
        x = step(x)
    return x


def low_words():
    for depth in range(1, 12):
        scale = 1 << depth
        inputs = [6561*(x+scale)+5651 for x in range(scale)]
        assert len({a % scale for a in inputs}) == scale
        for a in inputs:
            # Compare two high quotients with the very same low word.
            for arm in (0, 1):
                n = 3**arm*(a+1)-1
                other = n + 6561*scale*3**arm
                tag = arm
                for _ in range(depth):
                    assert (n-other) % 2 == 0
                    tag += n % 2
                    n, other = step(n), step(other)
                assert other-n == 6561*3**tag
    return 2*((1 << 12)-2)


def signed_rows():
    signs = set()
    for z in range(256):
        a, x = 6561*z+5651, 65536*z+56444
        K = a.bit_length()-1
        s = 5*K
        value = int(move(a, s) > 2) - int(move(3*a+2, s) > 2)
        word = tuple(int(move(y, s+16) > 2)
                     for y in (x, 9*x+8, 81*x+80))
        assert value == int(word == (0, 1, 0))-int(word == (1, 0, 1))
        signs.add(value)
    assert signs == {-1, 0, 1}


if __name__ == '__main__':
    partitions_count, masks = check_partitions()
    arms = low_words()
    signed_rows()
    print(f"Verified {partitions_count} partitions, {masks} mark patterns, "
          f"{arms} low-word lifts and 256 prescribed signed rows.")

def check_kernel():
    # Exact distance expansion on a finite ordered measure and rational
    # margins for the Gaussian lower estimate, using pi < 22/7.
    from itertools import product
    points, mass = (-6, -2, -1, 0, 4, 10), (1, 6, 3, 5, 2, 3)
    n = sum(mass)
    for bits in product((0, 1), repeat=len(points)):
        t = sum(p*b for p, b in zip(mass, bits))
        h = [p*(n*b-t) for p, b in zip(mass, bits)]
        lhs = sum(h[i]*h[j]*abs(x-y) for i, x in enumerate(points)
                  for j, y in enumerate(points))
        rhs = -2*sum((y-x)*sum(h[:i+1])**2
                     for i, (x, y) in enumerate(zip(points, points[1:])))
        assert lhs == rhs <= 0
    assert 3**5 < 2**8
    # 2*(.49)*(.51)*2/sqrt(pi) > .56.
    assert (4*49*51)**2*7 > 5600**2*22
    assert 54**2*2 > 34**2*5
    print("Verified distance expansion on 64 colorings and numerical margins.")


check_kernel()
