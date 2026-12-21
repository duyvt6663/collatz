"""Check the exact identities in Pieces.md, independently of its asymptotic theorem."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from random import Random
from runpy import run_path

assert __debug__
lift = run_path(str(Path(__file__).with_name("check_repeat.py")))


def affine(word):
    M, W, C = 1, 1, 0
    for row in word:
        f, w, bit = (3, 2, 1) if row == "A" else (9, 8, 0)
        M, W, C = f*M, w*W, f*C+bit*W
    assert 0 <= C <= M-W
    return M, W, C


def fixed_point(word):
    m, w, c = affine(word)
    return Fraction(c, m-w)


def verify(pieces):
    word = "".join(s for s, _ in pieces)
    M, V, C = affine(word)
    data = lift["read"](word)
    states, k, _ = lift["model"](word, data)
    z = states[0]
    assert abs(z)+7 <= 1512*data[0][k-1]
    assert M*z - 7*C == V*states[-1]
    tau = 0 if z % 2 else 7
    assert (z-tau) % 2
    terms = [M*(z-tau), M*tau]
    a, D = 0, 1
    for piece, template in pieces:
        b = a+len(piece)
        m, w, c = affine(piece)
        Va, Vb = data[0][a], data[0][b]
        Ma, Mb = data[1][a]//27, data[1][b]//27
        if template:
            assert piece == (template*(len(piece)//len(template)+1))[:len(piece)]
            alpha = fixed_point(template)
            r = len(piece) % len(template)
            beta = fixed_point(template[r:]+template[:r])
            D = lcm(D, alpha.denominator, beta.denominator)
            assert m*alpha-c == w*beta
            terms.append(-7*Va*(M//Ma)*alpha)
            if b < len(word):
                terms.append(7*Vb*(M//Mb)*beta)
        else:
            if c:
                ell = len(piece)-len(piece.lstrip('B'))
                assert c % 8**ell == 0 and (c//8**ell) % 2
                assert c*9**ell <= m*8**ell
            terms.append(-7*Va*(M//Mb)*c)
        a = b
    assert len(terms) <= 2*len(pieces)+1
    assert all((D*x).denominator == 1 for x in terms)
    total = D*sum(terms)
    assert total % V == 0
    assert abs(total-D*V*states[-1]) <= 7*D*V
    assert abs(total) >= 3*D*M-7*D*V


if __name__ == "__main__":
    rng = Random(4214)

    def rows(n):
        return ''.join(rng.choice('AB') for _ in range(n))

    for i in range(2000):
        parts = []
        for _ in range(rng.randint(1, 7)):
            if rng.getrandbits(1):
                u = rows(rng.randint(1, 10))
                parts.append((u*rng.randint(1, 4)+u[:rng.randrange(len(u))], u))
            else:
                parts.append((rows(rng.randint(1, 16)), None))
        verify(parts)
    print("Signed expansion and projection inputs verified for 2000 partitions.")
