"""Exact checks for PrescribedTriples.md and the final construction of SingleOmission.md."""
from itertools import product


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def state(x, tag, t):
    for _ in range(t):
        tag += x % 2
        x = step(x)
    return tag, x


def record(x, i, t):
    return state(3**i*(x+1)-1, i, t)


def test_shortest():
    # Exhaustive low words at time 16. Each pair represents the affine
    # output 3**tag * z + y for all lifts x + 2**16 * z.
    words = 2**16
    matches = []
    for x in range(words):
        a, b, c, d, e = [record(x, i, 16) for i in range(5)]
        if x % (2**15) != 2**15-1:
            assert a == b or b == c
        if a == d == e and b == c and a == (b[0]+1, 3*b[1]+2):
            matches.append(x)
    assert 56444 in matches
    assert [record(56444, i, 16) for i in range(5)] == [
        (9, 16955), (8, 5651), (8, 5651), (9, 16955), (9, 16955)]
    for k in range(6):
        for r in range(3**k):
            z = (r-56444)*pow(words, -1, 3**k) % 3**k
            for j in (0, 1):
                u = z+j*3**k
                x = words*u+56444
                assert x % 3**k == r
                v = 6561*u+5651
                assert [record(x, i, 16)[1] for i in range(5)] == [
                    3*v+2, v, v, 3*v+2, 3*v+2]
    print(words, "low words, exact sibling certificates at", matches)


def test_fair_words():
    # Signed gap expectation and the absolute moment agree in all tested
    # odd-stride samples, before passing to any Gaussian limit.
    count = 0
    for t in range(1, 11):
        for gap in (1, 2, 4):
            for offset in (-1, 0, 3**gap-1):
                def totals(k, b):
                    gaps = []
                    for x in range(2**t):
                        z = 3**k*x+b
                        gaps.append(state(3**gap*z+offset, gap, t)[0] -
                                    state(z, 0, t)[0])
                    assert sum(gaps) == gap*2**t
                    return sum(map(abs, gaps))
                expected = totals(0, 1)
                for k in (1, 2, 5):
                    for b in (1, 2, 3**k-1):
                        assert totals(k, b) == expected
                        count += 1
    print(count, "weighted tag checks")


def test_mesh():
    count = 0
    for n in range(1, 14):
        for w in product(range(2), repeat=n):
            changes = sum(x != y for x, y in zip(w, w[1:]))
            assert 2*(changes//2) == changes - (w[0] != w[-1])
            alternating = any(w[0] != w[i] and w[0] in w[i+1:]
                              for i in range(1, n-1))
            assert alternating == (changes >= 2)
            count += 1
    print(count, "binary lists")


def test_one_defect():
    # Moduli 2**r * 3**s * d. The last transition is deliberately changed.
    count = 0
    for r, s, d in ((2, 2, 5), (4, 4, 1), (3, 3, 11), (3, 3, 35)):
        mod = 2**r*3**s*d
        for k in range(5, 450):
            L = (3**(k+1)).bit_length()-k-2
            if L < r or pow(2, L, d) != 1 % d:
                continue
            if not 7*3**k < 5*2**(L+k) or not 2**(L+k+1) < 3**(k+1):
                continue
            A = next(a for a in range(2*d, 2*mod+1, 2*d)
                     if (a//2*3**(k+1)-1) % 2**r == 0 and
                     (a*2**k-1+pow(2, -L, 3**s)) % 3**s == 0)
            z, v = A*2**k-1, A*3**k-1
            y = 2**L*z
            assert z % 3 and y != step(v) and y % mod == step(v) % mod
            assert state(y, 0, L) == (0, z)
            assert state(z, 0, k) == (k, v)
            count += 1
    assert count > 0
    print(count, "cycles in deliberately modified maps")


if __name__ == '__main__':
    test_shortest()
    test_fair_words()
    test_mesh()
    test_one_defect()
