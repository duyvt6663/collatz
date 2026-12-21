"""Integer controls for the genuine lists and prediction argument."""
from fractions import Fraction as Q
from itertools import product


def val(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def predecessor(y):
    if y % 3 == 1:
        return (2*y+1)//3
    return (8*y//9 if y % 9 == 0 else None)


def affine(word):
    m, w, c = 1, 1, 0
    for r in word:
        if r == 'A':
            m, w, c = 3*m, 2*w, 3*c+w
        else:
            m, w, c = 9*m, 8*w, 9*c
    return m, w, c


def example(word):
    # Start at 9 mod 18. Impose the following A too, to ensure
    # the final label A in the transition count is legal.
    m, w, c = affine(word+'A')
    x0 = c*pow(m, -1, w) % w
    x0 += w*((9-x0)*pow(w, -1, 9) % 9)
    x0 += 9*w * (2**64)
    assert x0 % 18 == 9
    states = [x0]
    for r in word:
        x = states[-1]
        if r == 'A':
            assert x % 2
            y = (3*x-1)//2
        else:
            assert x % 8 == 0
            y = 9*x//8
        assert predecessor(y) == x
        states.append(y)
    return states


def test_word(word):
    states = example(word)
    x, y = states[0], states[-1]
    assert y % 18 == 9 and y**5 <= (x-1)**8
    returns = [i for i, z in enumerate(states) if z % 18 == 9]
    labels = word+'A'
    assert returns == [0] + [i for i in range(1, len(labels))
                              if labels[i-1:i+1] == 'BA']
    m = w = 1
    d_a = d_b = 0
    offsets = []
    total = Q(11*x-9)
    for i, r in enumerate(word):
        s = labels[i+1]
        m *= (3 if r == 'A' else 9)
        w *= (2 if r == 'A' else 8)
        d_a += r == s == 'A'
        d_b += r == s == 'B'
        e = int(r == s == 'B') - int(r == s == 'A')
        if e:
            offsets.append((val(w, 2), val(m, 3)))
        total += e*Q(w, m)
        assert total == (11*states[i+1]-(9 if s == 'A' else 8))*Q(w, m)
    assert total.numerator % w == 0
    assert len(offsets) == d_a+d_b
    assert all(j > i and l > k for (i, k), (j, l) in zip(offsets, offsets[1:]))
    q = len(returns)
    assert m == 27**(q-1)*3**d_a*9**d_b
    assert w == 16**(q-1)*2**d_a*8**d_b
    assert m*(x-1) <= w*(y-1)
    for i in returns[1:-1]:
        z = states[i]
        a = val(z-1, 2)
        b, rem = divmod(val(z, 3), 2)
        assert rem == 0 and a and b
        assert word[i-b-1:i+a+1] == 'A'+'B'*b+'A'*a+'B'
    return q


def periodic(prefix, period, suffix, reps):
    left = ''.join('B'*b+'A'*a for b, a in prefix)
    core = ''.join('B'*b+'A'*a for b, a in period)
    right = ''.join('B'*b+'A'*a for b, a in suffix)
    m0, w0, c0 = affine(left)
    m, w, c = affine(core)
    m1, w1, c1 = affine(right)
    assert 0 <= c <= m-w
    contraction = Q(w, m)**reps
    constant = (Q(c0, m0) + Q(w0, m0) *
                (Q(c, m-w)*(1-contraction) + contraction*Q(c1, m1)))
    M, W, C = affine(left + core*reps + right)
    assert Q(C, M) == constant and W == w0*w**reps*w1


if __name__ == '__main__':
    words = hits = cycles = 0
    for n in range(11):
        for middle in product('AB', repeat=n):
            hits += test_word('A'+''.join(middle)+'B')
            words += 1
    pairs = [(1, 1), (2, 1), (1, 2), (5, 3)]
    for size in range(1, 5):
        for cycle in product(pairs, repeat=size):
            for t in (1, 2, 9):
                periodic([(1, 2)], cycle, cycle[:size//2], t)
                cycles += 1
    print("Genuine paths:", words, "return entries:", hits, "cycle controls:", cycles)
