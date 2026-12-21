"""Construct and verify simultaneous finite failures on binary cylinders."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import product

ROWS = {"A": (3, 2, 1), "B": (9, 8, 0)}


def affine(word):
    # F_word(x)=(m*x-c)/v, S_word(x)=(v*x+c)/m.
    m = v = 1
    c = 0
    for letter in word:
        f, w, a = ROWS[letter]
        c = f*c+v*a
        m *= f
        v *= w
    return m, v, c


def residue(word):
    m, v, c = affine(word)
    return (c*pow(m, -1, v)) % v, v


def evaluate(coeffs, x):
    y = 0
    for a in reversed(coeffs):
        y = x*y+a
    return y


def valuation(a):
    assert a
    return (a & -a).bit_length()-1


def low(x):
    return x.numerator*pow(x.denominator, -1, 8) % 8


def step(x, letter):
    f, w, a = ROWS[letter]
    return (f*x-a)/w


def branch(r):
    return "A" if r % 2 else "B" if r % 8 == 0 else None


def coalesces(P, Q, word):
    # Detect R∘S_word = S_v by comparing the two affine endpoint values.
    # The sample rational functions are reduced and Q constant iff affine.
    if len(Q) != 1 or len(P) != 2:
        return None
    m, v, c = affine(word)
    x, y = [F(evaluate(P, F(b, m)), Q[0]) for b in (c, c+v)]
    remaining = valuation((y-x).numerator)-valuation((y-x).denominator)
    output = ""
    while remaining > 0:
        if x.denominator % 2 == 0 or y.denominator % 2 == 0:
            return None
        letter = branch(low(x))
        if not letter or letter != branch(low(y)):
            return None
        x, y = step(x, letter), step(y, letter)
        output += letter
        remaining -= valuation(ROWS[letter][1])
    if (x, y) == (0, 1):
        return output
    return None


def reject(P, Q, word):
    # Every r mod v in this cylinder gives identical polynomials mod v.
    r, v = residue(word)
    a, b = evaluate(P, r) % v, evaluate(Q, r) % v
    if not b:
        return None
    g = b & -b
    if a % g:
        return 0   # no integral image
    mod = v//g
    x = (a//g)*pow(b//g, -1, mod) % mod
    steps = 0
    while mod >= 8:
        letter = branch(x)
        if not letter:
            return steps+1   # fails to complete this many rows
        f, w, delta = ROWS[letter]
        mod //= w
        x = (f*x-delta)//w % mod
        steps += 1
    return None


def find_catalog_cylinder(word, catalog):
    certificate = []
    for P, Q in catalog:
        target = coalesces(P, Q, word)
        if target is not None:
            certificate.append((word, target))
            continue
        todo = deque([word])
        while todo:
            prefix = todo.popleft()
            cutoff = reject(P, Q, prefix)
            if cutoff is not None:
                certificate.append((prefix, cutoff))
                word = prefix
                break
            todo.extend((prefix+"A", prefix+"B"))
    return word, certificate


def follows(x, word):
    for letter in word:
        assert branch(x) == letter
        f, w, d = ROWS[letter]
        x = (f*x-d)//w
    return x


def verify():
    # Genuine inverse branches, a shift of the input tail, affine
    # candidates and nonlinear rational functions. Coefficients ascend.
    catalog = [
        ((1, 2), (3,)), ((0, 8), (9,)), ((5, 4), (9,)),
        ((-1, 3), (2,)), ((-1, 1), (1,)), ((-18, 1), (1,)),
        ((1, 1), (2,)), ((-1, 1), (2,)), ((0, 1), (3,)),
        ((-1, 2), (3,)), ((1, 1), (3,)), ((-5, 3), (4,)),
        ((1, 0, 1), (1, 2)), ((-1, 0, 1), (3, 4)),
        ((2, 1), (-1, 1)), ((1, -3, 1), (1, 0, 1)),
    ]
    word, proof = find_catalog_cylinder("ABAA", catalog)
    cutoff = max(k for _, k in proof if isinstance(k, int))
    counts = Counter()
    for (P, Q), (prefix, k) in zip(catalog, proof):
        assert word.startswith(prefix)
        if isinstance(k, str):
            assert coalesces(P, Q, prefix) == k
            counts["mergers"] += 1
        else:
            assert reject(P, Q, prefix) == k
            counts["rejections"] += 1
    for suffix in map("".join, product("AB", repeat=9)):
        r, v = residue(word+suffix)
        for a, mod in ((3, 9), (9, 27)):
            x = r+v*((a-r)*pow(v, -1, mod) % mod + mod)
            assert x % mod == a and x % 2 == 1
            follows(x, word+suffix)
            counts["starts"] += 1
            for (P, Q), (prefix, k) in zip(catalog, proof):
                y = F(evaluate(P, x), evaluate(Q, x))
                if isinstance(k, str) and y.denominator == 1:
                    assert follows(y.numerator, k) == follows(x, prefix)
                if y.denominator != 1 or not 1 < y < x:
                    continue
                if mod == 27 and y % 18 != 9:
                    continue
                assert isinstance(k, int) and k > 0
                z = y.numerator
                for _ in range(k):
                    letter = branch(z)
                    if not letter:
                        break
                    z = follows(z, letter)
                else:
                    raise AssertionError("unrejected candidate")
                counts["smaller integral images"] += 1
    print(word, "cutoff", cutoff, dict(counts))


if __name__ == "__main__":
    verify()
