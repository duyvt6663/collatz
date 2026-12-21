"""Exact finite tests for the lifted arithmetic and the doubling reduction."""
from fractions import Fraction
from itertools import product
from random import Random


def run(x, n):
    count = 0
    for _ in range(n):
        bit = x % 2
        count += bit
        x = (3*x+1)//2 if bit else x//2
    return x, count


def project(x, s, a, dest, sign, m, ell, index):
    scale = Fraction(3**m, 1 << ell) ** sign
    odd = 3**a
    base = 1 << s
    v = x % base
    r = v + base * ((dest-v)*pow(base, -1, odd) % odd)
    step = base * odd
    z = scale * x
    y = r + step * ((z-r)//step + index)
    assert y % base == v and y % odd == dest
    assert y-step*index <= z < y-step*index + step
    return y


def lifts():
    rng = Random(5116)
    count = [0, 0]
    contacts = [0, 0]
    for sign in (-1, 1):
        for s, a, g, index in product((2, 4, 5), (1, 3), (1, 2), (0, 1, 127)):
            for _ in range(32):
                m = rng.randrange(2, 10)
                ell = (8*m + 2)//5
                width = 4*s + 12
                dest = rng.randrange(3**a)
                M = max(m, g)
                R = (1 << width)*3**(M+a)
                x = (1 << 350) + rng.getrandbits(350)
                u, up = (project(z, s, a, dest, sign, m, ell, index)
                         for z in (x, x+R))
                duration = width-sign*ell
                assert up-u == (1 << duration)*3**(M+a+sign*m)
                for i in (0, 1):
                    l = sign+i
                    (w, b), (wp, bp) = (run(3**(i*g)*z, duration) for z in (u, up))
                    (v, k), (vp, kp) = (run(z//3**g if l == -1 else z*3**(l*g), width)
                                        for z in (x, x+R))
                    assert bp == b and wp-w == 3**(a+M+sign*m+i*g+b)
                    assert kp == k and vp-v == 3**(a+M+l*g+k)
                    count[sign > 0] += 1
                    # Exercise both signs of the true meeting relation.
                    if (sign, i) not in ((1, 0), (-1, 1)):
                        continue
                    for t in range(120):
                        if w == v and sign*m+i*g+b == l*g+k:
                            high_tag, low_tag = (g+k, b) if sign == 1 else (g+b, k)
                            high_t, low_t = (width, duration) if sign == 1 else (duration, width)
                            assert high_tag-low_tag == m and high_t-low_t == ell
                            contacts[sign > 0] += 1
                            break
                        b += w % 2
                        k += v % 2
                        w = (3*w+1)//2 if w % 2 else w//2
                        v = (3*v+1)//2 if v % 2 else v//2
    assert min(contacts) > 0
    print("Negative and positive lifts", count, "observed matched records", contacts)


def doubling():
    count = 0
    for n in range(1, 14):
        for word in product((0, 1), repeat=n):
            def changes(d):
                return sum(word[i] != word[(i+d) % n] for i in range(n))
            total = Fraction(0)
            for k in range(6):
                d = 1 << k
                triples = 0
                marked = set()
                for i in range(n):
                    a, b, c = (word[(i+r*d) % n] for r in range(3))
                    alt = int(a == c != b)
                    assert 2*alt == abs(a-b) + abs(b-c) - abs(a-c)
                    if alt:
                        start = i if a == 0 else (i+d) % n
                        assert (word[start], word[(start+d) % n]) == (0, 1)
                        assert word[(start-d) % n] == 1 or word[(start+2*d) % n] == 0
                        marked.add(start)
                        triples += 1
                assert len(marked) <= triples <= 2*len(marked)
                total += Fraction(triples, d)
                assert total + Fraction(changes(2*d), 2*d) == changes(1)
                count += 1
    print("Cyclic word and scale tests", count)


if __name__ == "__main__":
    assert __debug__
    lifts()
    doubling()
