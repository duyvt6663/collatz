"""Finite certificates for the minimum possible repeat ratio."""
from fractions import Fraction as F

BOUND = F(8192, 2187)
SEED = (
    'AAABBABAAAAAABAAABAABAAAAAAAABABBAAAAABABABAAAABAAAAABAAAAABABBA'
    'AAAABAAABAAABBABBBAABBAAABAAAABAAABAAAAABAAAABABBBBAAAABBABBBBAA'
    'AAAAAABBAAAAAAAAAAABAABAAAABBBAABABABAABBBABBAAAAABBBABAABABABBA'
    'BBBABABABABAAABABBBAAAABBAABABAABAAAAABAABBABBAAABAAABBAAAAAAAAA'
    'AABAABAABAABAABBAAAAAAAAABAAAAAABBABAABBBAAAAAAABAAAAAABBABAABAA'
    'AAABBAAAABABAABABBAAAABBBABAAABBBAABAAABBAAABBAABABAAAAABBABBBBA'
    'AAAAABAAAAAAAAAAAABBAAABBBAAAAABAABBABBAAAAABABAABBABAABAAAAABBA'
    'AAAABABAAABAAAABBAAAABBBBABBABBAAAAAAAAABABABAABABABBABAAABBAAAB'
)


def products(word):
    W, m = [1], [1]
    for a in word:
        W.append(W[-1] * (2 if a == 'A' else 8))
        m.append(m[-1] * (3 if a == 'A' else 9))
    return W, m


def exhaustive():
    # Every new match must be a suffix. Earlier violations persist.
    level = {'': F(0)}
    strict = []
    for n in range(1, 17):
        keep = {}
        for pre, old in level.items():
            for a in 'AB':
                word = pre+a
                W, m = products(word)
                v = max([old] + [F(W[n], m[b]) for b in range(1, n)
                                if word[b:] in pre])
                if v <= BOUND:
                    keep[word] = v
        level = keep
        strict.append(sum(v < BOUND for v in level.values()))
    assert len(level) == 7 and strict[-1] == 0
    assert level[SEED[:16]] == BOUND
    print('Strict counts at depths 1 through 16', strict)


def maximum(word):
    # Independently compare every pair of sites, including overlapping words.
    W, m = products(word)
    best = F(0)
    witness = None
    for b in range(1, len(word)):
        for a in range(b):
            length = 0
            while b+length < len(word) and word[b+length] == word[a+length]:
                length += 1
            if length and W[b+length]*best.denominator > m[b]*best.numerator:
                best, witness = F(W[b+length], m[b]), (a, b, length)
    assert best == BOUND
    return witness


def tail_bound():
    # Sum 3*(7/10)^35*b^2*(19/20)^b for b >= 497.
    r, N = F(19, 20), 497
    assert F(7, 10) < r**6
    tail = r**N * (N*N/(1-r) + 2*N*r/(1-r)**2 + r*(1+r)/(1-r)**3)
    assert 3*F(7, 10)**35*tail < F(1, 8)
    assert 8*3**8*8 < 2**24
    assert F(9, 8)**6 > 2 and F(3, 2)**2 > 2
    assert F(29, 20)**3 < F(29, 20)**2 + 1
    assert F(80, 79) < F(7, 10)*F(29, 20)
    upper = F(147, 100)
    assert upper**3-upper**2 > 1 and 1/upper**3 > F(31, 100)
    assert F(23, 20)**5 > 2
    v = F(99, 100)
    assert F(23, 20)*(1-F(31, 200))*F(80, 79)*F(200, 199) < v
    assert v**16000*(16000/(1-v)+v/(1-v)**2) < F(1, 8)


def ordinary():
    u = 524405519721
    assert u % 18 == 9
    X = x = (3*u-1)//2
    word = ''
    for _ in range(34):
        if x % 2:
            word += 'A'
            x = (3*x-1)//2
        else:
            assert x % 8 == 0
            word += 'B'
            x = 9*x//8
    W, _ = products(word)
    assert x % 8 == 4
    assert 27*W[26] <= 12*(X-1) < 27*W[27] and 21*X < 27*W[28]
    print('Ordinary prefix', word, 'maximizing pair and length', maximum(word))


if __name__ == '__main__':
    assert __debug__
    exhaustive()
    assert len(SEED) == 512 and SEED[-16:] not in SEED[:-1]
    assert SEED[:497].count('A') == 328
    print('Seed maximizing pair and length', maximum(SEED))
    tail_bound()
    ordinary()
