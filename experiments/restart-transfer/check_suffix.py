"""Prescribe arbitrary finite rows after passing the initial jump windows."""
from itertools import product
from pathlib import Path
from runpy import run_path


core = run_path(str(Path(__file__).with_name("check_beyond.py")))
lift, prefix = core["lift"], core["prefix"]


def target(word):
    # Invert rows at successively greater binary precision, ending at 2 mod 8.
    x, M = 2, 8
    for a in word[::-1]:
        w, f = (2, 3) if a == 'A' else (8, 9)
        M *= w
        x = (w*x + (a == 'A'))*pow(f, -1, M) % M
    return x


def read(x, word):
    residues = []
    for a in word:
        w, f = (2, 3) if a == 'A' else (8, 9)
        assert x % w == (a == 'A')
        residues.append(x % 8)
        x = (f*x - (a == 'A'))//w
    return x, residues


def check(word, s, suffix):
    b, P, _, _, _ = prefix(word)
    y, M = target(suffix), 8**(len(suffix)+1)
    h = y*pow(9**s, -1, M) % M
    a, m = lift(64, b, 3, 27, len(word)+word.count('B'))
    c, w = lift(729, h*8**s, 2, 8, 3*(s+len(suffix)))
    n = a + m*((c-a)*pow(m, -1, w) % w)
    if 6*n < m:
        n += m*w
    L = 6*n
    assert L >= m and (1+39*pow(2, L, P)-b) % P == 0
    v = (1+39*pow(3, L, 8**s*M)) % (8**s*M)
    x, _ = read(v, 'B'*s)
    assert x % M == y % M
    end, seen = read(x, suffix)
    end_y, expected = read(y, suffix)
    assert seen == expected and end % 8 == end_y % 8 == 2


def witness():
    word, L, s, suffix = 'BAABA', 77370, 3, 'ABAAA'
    b, P, W, k, restarts = prefix(word)
    z, r = divmod(1 + 39*2**L - b, P)
    assert r == 0
    u = 9 + 18*(k+W*z)
    X = (3*u-1)//2
    assert read(X, word)[0] == 1 + 39*2**L
    assert read(1 + 39*3**L, 'B'*s + suffix)[0] % 8 == 2
    Z = W*2**L
    assert 216*Z <= 12*(P//27)*(X-1)
    assert all(21*m*X < 1728*Z for _, m in restarts)
    print(word, L, 'B'*s+suffix, 'bits in u', u.bit_length())


if __name__ == '__main__':
    assert __debug__
    tests = 0
    for n in range(7):
        for tail in product('AB', repeat=n):
            for word in ('', 'BA', 'BABA', 'BAABA'):
                for s in (3, 4, 9):
                    check(word, s, ''.join(tail))
                    tests += 1
    print(tests, 'prefix, B length and suffix combinations')
    witness()
