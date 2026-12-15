"""Check the block formula used in N171/N173/N176/N177 on random words and seeds:
traversing a word of length l with a odd inputs sends u to (3^a u + D)/2^l with 0 <= D <= 3^l - 2^l,
and h turns of a word give (Z/X)^h (u + D/(Z-X)) - D/(Z-X).  Same for 3n-1 (D <= 0) and 5n+1."""
import random
from fractions import Fraction as Fr
from common import step, parity_word, compose, residue
random.seed(1)
for (k, c) in [(3, 1), (3, -1), (5, 1)]:
    worst = 0
    for trial in range(3000):
        l = random.randint(1, 60)
        x = random.getrandbits(random.randint(1, 120)) + 1
        w, y = parity_word(x, l, k, c)
        Z, D, X = compose(w, k, c)
        assert (Z*x + D) % X == 0 and (Z*x + D)//X == y
        if c > 0: assert 0 <= D <= k**l - 2**l
        else: assert -(k**l - 2**l) <= D <= 0
        # power formula: choose a short word v, a seed that follows v^h
        v = [random.randint(0, 1) for _ in range(random.randint(1, 6))]
        h = random.randint(1, 8)
        u = residue(v*h, k, c) + (random.getrandbits(40) << (len(v)*h))
        Zv, Dv, Xv = compose(v, k, c)
        assert Zv != Xv
        fx = Fr(Dv, Zv - Xv)
        pred = Fr(Zv**h, Xv**h)*(u + fx) - fx
        _, real = parity_word(u, len(v)*h, k, c)
        assert pred == real, (v, h, u)
        assert parity_word(u, len(v)*h, k, c)[0] == v*h
    print(f"map {k}x{'+' if c>0 else '-'}{abs(c)}: 3000 random words, block formula, D range and power formula all exact")
