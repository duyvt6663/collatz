"""Independent checks for W105 (identity, sign test), W106 (constants, realizations), W107 (directed rounding), W108 constant."""
import random
from fractions import Fraction as F
from engine import realize, T

random.seed(105)
def affine(word, sign=1):
    """(a, D) with 2^l T_w(y) = 3^a y + sign*D(w), built step by step: D(we) = 3^e D + e 2^l."""
    a = D = 0
    for l, e in enumerate(word):
        D = 3**e * D + e * (1 << l); a += e
    return a, D

def Cpart(d):
    d = abs(d)
    if d == 0: return 1
    for p in (2, 3):
        while d % p == 0: d //= p
    return d

def orbit(x, n, sign=1):
    out = [x]
    for _ in range(n): out.append(T(out[-1], sign))
    return out

# (1) the W105 identity, with up to 3 balanced intervals, both signs, actual integer orbits
checks = 0
for sign in (1, -1):
    for trial in range(400):
        m = random.randint(6, 40)
        v = [random.randint(0, 1) for _ in range(m)]
        w = v[:]
        cuts = sorted(random.sample(range(m + 1), 2 * random.randint(1, 3)))
        holes = list(zip(cuts[::2], cuts[1::2]))
        for a, b in holes:
            seg = w[a:b]; random.shuffle(seg); w[a:b] = seg      # same odd count inside each interval
        x = realize(v, sign, random.randint(0, 10**5)); y = realize(w, sign, random.randint(0, 10**5))
        A = sum(v)
        lhs = (1 << m) * (orbit(y, m, sign)[m] - orbit(x, m, sign)[m])
        rhs = 3**A * (y - x)
        for a, b in holes:
            _, dv = affine(v[a:b]); _, dw = affine(w[a:b])
            d = sign * (dw - dv)
            aux = (1 << a) * 3**sum(v[b:]) * d
            assert Cpart(aux) == Cpart(d)
            rhs += aux
        assert lhs == rhs, (sign, v, w, holes)
        checks += 1
print('W105 identity (own affine numerators, both signs, 1-3 balanced intervals):', checks, 'passed')

# (2) sign test: the conclusion m <= log2 x_p + qG + o(m+p) fails on every periodic orbit, of either sign.
# The proof needs x_p -> infinity: z = x_p - x is the leading coordinate.  On a cycle z takes finitely many values.
for sign, x, per in [(1, 1, 2), (-1, 5, 3), (-1, 17, 11)]:
    o = orbit(x, 40 * per, sign)
    bits = [y & 1 for y in o]
    p = m = 20 * per
    same = bits[:m] == bits[p:p+m]
    print(f"3n{'+' if sign > 0 else '-'}1 cycle through {x}: rows identical (G=0) for m=p={m}: {same}; z = x_p - x = {o[p]-x}; "
          f"m={m} vs log2 x_p = {o[p].bit_length()}: conclusion fails, as it must (no escape, no dominance)")

# (3) dominance illustration on a long finite climb (3n+1): corrections stay bounded, z grows
x = (1 << 120) - 1
o = orbit(x, 400)
def corr(start, m):
    s = o[start]; prod = F(1)
    for i in range(start, start + m):
        if o[i] & 1: prod *= 1 + F(1, 3 * o[i])
    return s * (prod - 1)
for p in (20, 40):
    m = 60          # windows stay inside the 120-step climb
    print(f'climb from 2^120-1: p={p}: z={float(o[p]-x):.3e}, unshifted correction={float(corr(0, m)):.4f}, shifted={float(corr(p, m)):.4f}')

# (4) W106 constants with rigorous bounds on q = log2 3
lo, hi = F(158496, 100000), F(158497, 100000)
assert 2**158496 < 3**100000 < 2**158497
val = lambda qq: 230 - 139 * qq
print('W106: 230-139q in', float(val(hi)), float(val(lo)))
def blk(L): return L + 5, L + 2          # (time, odd count) of a W102 block with parameter L
for name, f in [('A,C: 2t-qa', lambda t, a, qq: 2*t - qq*a), ('B: 2(t-qa)', lambda t, a, qq: 2*(t - qq*a)), ('D: t-qa', lambda t, a, qq: t - qq*a)]:
    print('  per-block', name, {L: round(float(f(*blk(L), F(1584962500721, 10**12))), 4) for L in (8, 9)})
print('  4(26-10q)+9(14-11q) =', float(4*(26 - 10*F(1584962500721, 10**12)) + 9*(14 - 11*F(1584962500721, 10**12))))

# (5) W106 realizations by my own lifting, random lists, random permutation B'
def block(L): return [1] * (L + 1) + [0, 1, 0, 0]
def blocks(ls): return [e for L in ls for e in block(L)]
for r in range(1, 5):
    A = [random.choice([8, 9]) for _ in range(2*r)]; B = [random.choice([8, 9]) for _ in range(3*r)]
    C = [random.choice([8, 9]) for _ in range(2*r)]; Dd = [random.choice([8, 9]) for _ in range(3*r)]
    Bp = B[:]; random.shuffle(Bp)
    pre = blocks(A + B + C + Dd); v = blocks(A + B + C); w = blocks(A + Bp + C)
    x = realize(pre + w + [1], 1)
    o = orbit(x, len(pre) + len(w))
    assert [y & 1 for y in o[:len(pre) + len(w) + 1]] == pre + w + [1]
    p, m = len(pre), len(v)
    a0, b0 = len(blocks(A)), len(blocks(A + B))
    lhs = (1 << m) * (o[p + m] - o[m])
    _, dv = affine(v[a0:b0]); _, dw = affine(w[a0:b0])
    rhs = 3**sum(v) * (o[p] - x) + (1 << a0) * 3**sum(v[b0:]) * (dw - dv)
    assert lhs == rhs
    for lst in (A, B, C, Dd, Bp):
        a, Dl = affine(blocks(lst)); assert 0 < Dl < 2 * 3**a
    print(f'W106 r={r}: realized ({len(pre)+len(w)} bits), identity ok, corrections < 2; log2 seed = {x.bit_length()-1}, bound 9.69r = {9.69*r:.1f}')

# (6) W107 constants with directed rounding (f must use hi for an upper bound and lo where it enters negatively)
q_lo, q_hi = lo, hi
f_hi, f_lo = 11*q_hi - 14, 11*q_lo - 14
d_lo = 14 - 4*f_hi
G_lo = sum((4*q_lo/5)**s for s in range(10)); Q_hi = sum(q_hi**s for s in range(10))
const_lo = -61 + 10*q_lo + 19*f_lo        # = 9+10q-f-5d, increasing in q
print('W107: (dG-5)/Q >=', float((d_lo*G_lo - 5)/Q_hi), '; 5dG-1 >=', float(5*d_lo*G_lo - 1), '; 9+10q-f-5d >=', float(const_lo),
      '; 14/f >', float(14/f_hi), '; 15/(12q-15) >', float(15/(12*q_hi - 15)))
print('W108: 72-42q >', float(72 - 42*q_hi), '; 11 log2(27/16) >', float(11*(3*q_lo - 4)))
