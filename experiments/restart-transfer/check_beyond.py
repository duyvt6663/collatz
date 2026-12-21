"""Check the finite obstruction to forcing a jump beyond the last window."""
from collections import Counter
from itertools import product


def prefix(word):
    """Return b, P, W, k with x_d = b + P z iff X = 13 + 27*(k + W z)."""
    b, P, W, k = 13, 27, 1, 0
    restarts = [(0, 1)]
    for i, a in enumerate(word, 1):
        w, f = (2, 3) if a == 'A' else (8, 9)
        r, = (j for j in range(w) if (b + P*j) % w == (a == 'A'))
        k += W*r
        b = (f*(b + P*r) - (a == 'A')) // w
        P, W = P*f, W*w
        if word[i-2:i] == 'BA':
            restarts.append((i, P//27))
    assert b % 27 == 13 and restarts[-1][0] == len(word)
    return b, P, W, k, restarts


def lift(base, target, prime, scale, precision):
    # Solve 1+39*base^n = target, adding one digit at each stage.
    n, step = 0, 1
    assert (40-target) % scale == 0
    for _ in range(precision):
        scale *= prime
        n, = (v for v in range(n, n+step*prime, step)
              if (1+39*pow(base, v, scale)-target) % scale == 0)
        step *= prime
    return n, step


def exponent(word, b, P, s):
    a, m = lift(64, b, 3, 27, len(word)+word.count('B'))
    c, w = lift(729, 2*8**s, 2, 8, 3*s-1)
    assert P == 27*m
    n = a + m*((c-a)*pow(m, -1, w) % w)
    assert 0 <= n < m*w
    if 6*n < m:
        n += m*w
    L = 6*n
    assert L >= m and L % 6 == 0
    for length in (L, L+6*m*w):
        assert (1 + 39*pow(2, length, P) - b) % P == 0
        assert (1 + 39*pow(3, length, 4*8**s)) % (4*8**s) == 2*8**s
    return L


def replay(word, data, L, s, counts):
    """Build full integers, using exact run formulas to skip the long A run."""
    b, P, W, k, restarts = data
    d = len(word)
    z, rem = divmod(1 + (39 << L) - b, P)
    assert z >= 0 and rem == 0
    u = 9 + 18*(k + W*z)
    X = x = (3*u-1)//2
    assert u % 18 == 9
    for i, a in enumerate(word, 1):
        if a == 'A':
            assert x % 2 == 1
            x = (3*x-1)//2
        else:
            assert x % 8 == 0
            x = 9*(x//8)
        if word[i-2:i] == 'BA':
            assert x % 27 == 13
    assert x == 1 + (39 << L)
    Z = W << L
    assert 38*Z <= (P//27)*(X-1) <= (P//27)*X <= 40*Z
    pow3 = 3**L
    y = 1 + 39*pow3
    assert y % (4*8**s) == 2*8**s
    for _ in range(s):
        assert y % 8 == 0
        y = 9*(y//8)
    assert y % 4 == 2

    def jump(j, m):
        # Physical edge d+j. Its restart scale Q is multiplied by f.
        # The test is 24 * |b'/Q' - b/Q| >= 1 with Q' = f*Q.
        f, w = (3, 2) if j < L else (9, 8)
        p = pow3//3**(L-j) if j < L else pow3*9**(j-L)
        x = 1 + 39*p*2**(L-j) if j < L else (1 + 39*pow3)*9**(j-L)//8**(j-L)
        assert x % w == (w == 2)
        q = (P//m)*p
        y = (f*x-(w == 2))//w
        return 24*abs(y % (f*q) - f*(x % q)) >= f*q

    for i, m in restarts:
        # Find the crossing by bit length, then check both bounding widths.
        t = (12*m*(X-1)//(27*W)).bit_length()-1
        j = t if t < L else L+(t-L)//3
        assert 0 <= j <= L+1 and (i != d or j == L+1)
        width = W << (min(j, L)+3*max(0, j-L))
        assert 27*width <= 12*m*(X-1) < 27*width*(2 if j < L else 8)
        assert jump(j, m)
        counts['second' if jump(j+1, m) else 'first'] += 1
        assert 21*m*X < 1728*Z
        assert all(not jump(k, m) for k in range(j+2, L+s))
    counts['integers'] += 1
    counts['max restarts'] = max(counts['max restarts'], len(restarts))
    return u.bit_length()


if __name__ == '__main__':
    assert __debug__
    counts = Counter()
    words = [''] + [''.join(w)+'BA' for n in range(9) for w in product('AB', repeat=n)]
    for word in words:
        data = prefix(word)
        for s in range(3, 9):
            L = exponent(word, *data[:2], s)
            counts['pairs'] += 1
            if L <= 1_050_000 or (word == "BABABBA" and s == 3):
                bits = replay(word, data, L, s, counts)
                if word in ('', 'BA', 'BABA', 'BABABBA'):
                    print(word or 'empty', 's', s, 'L', L, 'bits in u', bits)
    print(len(words), 'prefixes', dict(counts))
