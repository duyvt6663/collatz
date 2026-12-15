"""Independent rebuild of the W260 construction from its text (no author code).

For each m: build the words, solve the two congruences by my own method (bit-by-bit 2-adic
lift for y mod 2^t, modular inverse mod 3^(a-1) for the prefix condition), take y in [Q,2Q),
recover x, then replay every state with exact integers and test every W260 claim.
"""
import sys
from fractions import Fraction as F
from common import T, path, first_from_below


def words(m):
    P = F(1)
    pre, up, lo = ['11'], ['0'], ['1']       # first aligned step: V even, y odd
    for _ in range(m):
        if P < F(32, 27):
            pre.append('101'); up.append('110'); lo.append('101'); P *= F(9, 8)
        else:
            pre.append('10101'); up.append('10110'); lo.append('11100'); P *= F(27, 32)
        assert 1 <= P < F(4, 3)
    pre.append('1')
    extra = 0
    while P < F(32, 9):
        up.append('110'); lo.append('101'); P *= F(9, 8); extra += 1
    up.append('01100'); lo.append('00101')
    return ''.join(pre), ''.join(up), ''.join(lo), extra


def affine(w):
    """v -> (3^a v + C)/2^n for parity word w (time order, 1 = odd)."""
    a, C = 0, 0
    for i, b in enumerate(w):
        if b == '1':
            C = 3*C + 2**i
            a += 1
    return a, C


def lift(word):
    """Residue r mod 2^len(word) whose first len(word) parities under T are word."""
    r = 0
    for k in range(len(word)):
        for cand in (r, r + 2**k):
            if all(str(z % 2) == b for z, b in zip(path(cand, k), word[:k+1])):
                r = cand
                break
        else:
            raise AssertionError
    return r


def lift_fast(word):
    # same as lift but incremental: track the affine image of the residue class
    r, n = 0, 0
    a, C = 0, 0
    for k, b in enumerate(word):
        # current state of r after k steps = (3^a r + C)/2^k (exact for every member of class mod 2^k? only its parity matters)
        val = (3**a * r + C) >> k
        if str(val % 2) != b:
            r += 2**k
            val = (3**a * r + C) >> k
            assert str(val % 2) == b
        if b == '1':
            C = 3*C + 2**k
            a += 1
    return r


def build(m):
    pre, up, lo, extra = words(m)
    d, t = len(pre), len(lo)
    assert len(up) == t
    a, C = affine(pre)
    r2 = lift_fast(lo)                       # y mod 2^t
    M3 = 3**(a-1)
    rhs = C - 5 * 2**d                       # 3^a x = 2^d (3y+5) - C  <=>  3*2^d y = C - 5*2^d (mod 3^a)
    assert rhs % 3 == 0
    r3 = (rhs//3) * pow(2**d, -1, M3) % M3   # y mod 3^(a-1)
    Q = 2**t * M3
    y = r2 + 2**t * (((r3 - r2) * pow(2**t, -1, M3)) % M3)
    y += Q * ((Q - y + Q - 1)//Q) if y < Q else 0
    assert Q <= y < 2*Q and y % 2**t == r2 and y % M3 == r3
    num = 2**d * (3*y + 5) - C
    assert num % 3**a == 0
    x = num // 3**a
    return x, y, d, t, pre, up, lo, extra


def check(m, deep=False):
    x, y, d, t, pre, up, lo, extra = build(m)
    X = path(x, d + t)
    U = path(y, t)
    out = {}
    assert x % 2 == 1 and y % 2 == 1
    assert ''.join(str(z % 2) for z in X[:d]) == pre, 'prefix word'
    assert ''.join(str(z % 2) for z in X[d:d+t]) == up, 'upper word'
    assert ''.join(str(z % 2) for z in U[:t]) == lo, 'lower word'
    assert X[d] == 3*y + 5
    assert x < y < T(x)
    assert all(X[d+i] != U[i] for i in range(t)) and X[d+t] == U[t]
    assert all(y < z < 12*y for z in X[1:]), 'band X'
    assert all(y < z < 12*y for z in U[1:]), 'band U'
    match = ''.join('1' if p == q else '0' for p, q in zip(up, lo))
    assert '111' not in match
    # matches computed from the actual states, not the words
    match2 = ''.join('1' if X[d+i] % 2 == U[i] % 2 else '0' for i in range(t))
    assert match2 == match
    # difference two at every block boundary (lower block lengths)
    assert X[d+1] - U[1] == 2
    # least time from below y to y: exactly 3
    assert first_from_below(y, y, 3) == 3
    v = (8*y - 5)//9
    assert 9*v == 8*y - 5 and 0 < v < y and path(v, 3)[-1] == y and y % 9 == 4
    assert X[d-4] * 9 == 16*y + 17
    out = dict(m=m, bits=y.bit_length(), lag=d, meet=t, extra_G=extra,
               maxX_over_y=float(F(max(X[1:]), y)), minX_over_y=float(F(min(X[1:]), y)),
               maxU_over_y=float(F(max(U[1:]), y)), longest_match_run=max(len(s) for s in match.split('0')),
               third_route=t+3, selected=d+t)
    if deep:
        # direct BFS (no residue argument) on the meeting state: competitor arrival time t+3
        out['bfs_first_from_below_y_to_y'] = first_from_below(y, y, 6)
    return out


if __name__ == '__main__':
    ms = list(range(1, 301)) + [500, 1000, 2000]
    worst = dict(maxX=0, maxU=0, minX=99)
    for m in ms:
        o = check(m, deep=(m <= 20))
        worst['maxX'] = max(worst['maxX'], o['maxX_over_y'])
        worst['maxU'] = max(worst['maxU'], o['maxU_over_y'])
        worst['minX'] = min(worst['minX'], o['minX_over_y'])
        if m in (1, 2, 3, 10, 100, 1000, 2000):
            print(o)
    print('all m checked:', len(ms), 'worst ratios over all m:', worst)
    x, y, d, t, *_ = build(1)
    print('m=1 explicit: x =', x, ' y =', y, ' d =', d, ' t =', t, ' v=(8y-5)/9 =', (8*y-5)//9)
    x, y, d, t, *_ = build(1000)
    print('m=1000: x has', x.bit_length(), 'bits; y has', y.bit_length(), 'bits; d,t =', d, t,
          '; d/log2(y) = %.4f, t/log2(y) = %.4f' % (d/y.bit_length(), t/y.bit_length()))
