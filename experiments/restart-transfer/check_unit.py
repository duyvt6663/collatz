"""Independent integer checks for the unit slope difference criterion."""
from itertools import product


def data(word):
    m, v, c = [1], [1], [0]
    for a in word:
        f, w = (3, 2) if a == 'A' else (9, 8)
        c.append(f*c[-1]+(a == 'A')*v[-1])
        m.append(f*m[-1])
        v.append(w*v[-1])
    return m, v, c


def read(word, x):
    path = [x]
    for a in word:
        f, w = (3, 2) if a == 'A' else (9, 8)
        assert x % w == (a == 'A')
        x = (f*x-(a == 'A'))//w
        path.append(x)
    return path


def canonical(word):
    m, v, c = data(word)
    return c[-1]*pow(m[-1], -1, v[-1]) % v[-1]


def witness(word, x, t):
    """Construct an exact collision for slope numerator t."""
    m, v, c = data(word)
    vals = read(word, x)
    assert 0 < t*vals[-1] < m[-1]
    n = len(word)
    h = [0]*n+[t]
    for i in reversed(range(n)):
        f = m[i+1]
        h[i] = h[i+1]*pow(v[i+1]//v[i], -1, f) % f
        if (word[i] == 'B' and 2*h[i] > f) or (word[i] == 'A' and h[i]):
            h[i] -= f

    def digits():
        b = [h[0]]
        for i in range(n):
            d, r = divmod(h[i+1]-(v[i+1]//v[i])*h[i], m[i+1])
            assert not r
            b.append(d)
        assert max(map(abs, b)) <= 8
        return b

    need = -sum(d*z for d, z in zip(digits(), vals))
    assert 0 <= need <= word.count('A')
    for i in [i for i, a in enumerate(word) if a == 'A'][:need]:
        h[i] += m[i+1]
    b = digits()
    assert sum(d*z for d, z in zip(b, vals)) == 0
    assert sum(d*f*(v[-1]//w) for d, f, w in zip(b, m, v)) == t
    assert sum(d*k*(v[-1]//w) for d, k, w in zip(b, c, v)) == t*x
    return b


def all_y(word, bound=8):
    """Search backward from slope 1. Values of the correction are deduplicated."""
    m, v, c = data(word)
    states = {(1, 0)}
    for i in range(len(word), 0, -1):
        w = v[i]//v[i-1]
        d = c[i]*(v[-1]//v[i])
        prev = set()
        for t, y in states:
            for b in range(-bound, bound+1):
                r, rem = divmod(t-b*m[i], w)
                if rem == 0:
                    prev.add((r, y+b*d))
        states = prev
    return {y for t, y in states if abs(t) <= bound}


def check():
    words = gaps = forced = zeros = 0
    for n in range(1, 10):
        for letters in product('AB', repeat=n):
            word = ''.join(letters)
            a = word.count('A')
            m, v, c = data(word)
            x = canonical(word)
            vals = read(word, x)
            yset = all_y(word)
            words += 1
            for y in yset:
                assert abs(y) <= (24*a+1)*v[-1]
                assert (y-x) % v[-1] == 0
            if vals[-1]:
                for t in range(1, min(7, (m[-1]-1)//vals[-1])+1):
                    witness(word, x, t)
                    gaps += 1
                assert x in yset
            q = 1
            while q <= 2*a:
                assert {(y-x)//v[-1] % q for y in yset if y >= 2} == set(range(q))
                forced += q
                q *= 2

            # The suffix fixes exactly one of q residues of the free quotient.
            q = 1 << (8*(24*(a+1)+1)).bit_length()
            positive = [y for y in yset if y >= 2]
            residues = {y % (q*v[-1]) for y in positive}
            assert len(residues) == len(positive)
            for suffix in ('A'*q.bit_length(), 'B'*q.bit_length(), 'AB'*q.bit_length()):
                z = canonical(word+suffix)
                r = read(word, z)
                hit = z % (q*v[-1]) in residues
                if hit:
                    y = next(y for y in positive if (y-z) % (q*v[-1]) == 0)
                    assert y == z % (q*v[-1])
                    assert (r[0]-y)//v[-1] % q == 0
                else:
                    zeros += 1
    assert zeros
    print('Unit gap checks', words, 'words,', gaps, 'constructed collisions,',
          forced, 'automatic residues,', zeros, 'failed longer tests')


if __name__ == '__main__':
    assert __debug__
    check()
