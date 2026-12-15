"""Integer replay of the lag construction. Run alongside replay.py."""
from fractions import Fraction as F
from replay import path


def affine(word):
    a = c = 0
    for i, bit in enumerate(word):
        if bit == '1':
            a += 1
            c = 3*c + 2**i
    return 3**a, c


def test(m):
    p = F(1)
    prefix, upper, lower = '11', '0', '1'
    for _ in range(m):
        if p < F(32,27):
            prefix += '101'
            upper += '110'
            lower += '101'
            p *= F(9,8)
        else:
            prefix += '10101'
            upper += '10110'
            lower += '11100'
            p *= F(27,32)
    prefix += '1'
    while p < F(32,9):
        upper += '110'
        lower += '101'
        p *= F(9,8)
    upper += '01100'
    lower += '00101'
    d, t = len(prefix), len(lower)
    a, c = affine(prefix)
    r, h = affine(lower)
    n, f = 2**t, a//3
    z = -h*pow(r,-1,n) % n
    w = ((c-5*2**d)//3)*pow(2**d,-1,f) % f
    y = n*f + z + n*((w-z)*pow(n,-1,f)%f)
    x, rem = divmod(2**d*(3*y+5)-c, a)
    assert rem == 0 and y%9 == 4 and d>3
    X, U = path(x,d+t), path(y,t)
    assert x < y < X[1] and X[d] == 3*y+5
    for v, word in [(X, prefix+upper), (U, lower)]:
        assert ''.join(str(i%2) for i in v[:-1]) == word
        assert y < min(v[1:]) <= max(v[1:]) < 12*y
    assert X[-1] == U[-1] and all(i != j for i,j in zip(X[d:-1],U[:-1]))
    assert '111' not in ''.join(str(int(i==j)) for i,j in zip(upper,lower))
    v = (8*y-5)//9
    assert 0 < v < y and path(v,3)[-1] == y
    assert len(set(X)) == len(X) and len(set(U)) == len(U)
    return y.bit_length(), d, t


if __name__ == '__main__':
    for m in [*range(1,101), 200, 500, 1000]:
        result = test(m)
        if m in (1, 10, 100, 1000):
            print(m, *result)
