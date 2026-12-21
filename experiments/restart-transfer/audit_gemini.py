"""Verify the Gemini audit and extensions against the original file at a02d899."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re
import sys

PIN = "9cf9aa264516a068c73fbb2be24e62a5c66c0e38675792e4acd2ecb14ef16982"
M, TOP = 3**8, 900000
P, Q, DEN = 203, 249, 750000


def read_table(source):
    data = Path(source).read_bytes()
    assert sha256(data).hexdigest() == PIN
    text = data.decode()
    nums = int(re.search(r"nums := (0x[0-9a-f]+)", text).group(1), 16)
    block = text.split("private def cert815Table : Oct Table64 := ", 1)[1]
    block = block.split("private def cert815Get", 1)[0]
    words = [int(chunk, 16) for chunk in re.findall(r"0x[0-9a-f]+", block)]
    assert len(words) == 512

    def unpack(t, i):
        return (t >> (20*i)) % (1 << 20)

    def weight(b, r):
        idx = 64*b + 8*(r%8) + (r//8)%8
        return unpack(words[idx], r//64)

    weights = [[weight(b, r) for r in range(M)] for b in range(8)]
    orig = [unpack(nums, j) for j in range(16)]
    return weights, orig


def floor_ratio(a, b, p=P, q=Q, den=DEN):
    """Floor of den*(a/b)^(p/q). Floating point only proposes the answer."""
    x = int(den*(a/b)**(p/q))
    assert x**q * b**p <= a**p * den**q < (x+1)**q * b**p
    return x


def verify(weights, orig):
    new = [0] + [floor_ratio(3, 1 << j) for j in range(1, 16)]
    assert max(new) < 1 << 20
    assert orig == [0] + [floor_ratio(3, 1 << j, 163, 200, 30000) for j in range(1, 16)]
    upper = [floor_ratio(1, 1 << d, den=10**9)+1 for d in range(16)]
    real_lo = [0] + [floor_ratio(3, 1 << j, 163, 200, 10**9) for j in range(1, 16)]
    results = [[], []]
    tail_max = 0
    landing_min = TOP*DEN
    for b in range(8):
        for v in range(3*M):
            if not v % 3:
                continue
            base = weights[b][v % M]
            assert 1 <= base <= TOP
            terms = []
            for j in range(1, 16):
                n = v << j
                if n%9 in (4, 7) and b+j >= 2:
                    u = (n-1)//3
                    terms.append((j, weights[min(7, b+j-2)][u % M]))
            for values, coeffs, den in zip(results, (orig, new), (30000, DEN)):
                lhs = den * base
                rhs = sum(coeffs[j]*w for j, w in terms)
                assert lhs < rhs
                values.append((rhs, lhs, b, v))
            raw = sum(real_lo[j]*w for j, w in terms)
            assert raw > 1000706 * 1000 * base
            if (b, v) == (7, 12575):
                assert raw+sum(w for _, w in terms) < 1000707 * 1000 * base
            for i, _ in terms:
                if i >= 2:
                    tail = sum(upper[j-i]*w for j, w in terms if j >= i)
                    tail_max = max(tail_max, tail)
            if b == 0:
                landing = sum(new[j]*weights[0][((v << j)-1)//3 % M]
                              for j in range(4, 8) if (v << j)%9 in (4, 7))
                landing_min = min(landing_min, landing)
    for values in results:
        assert len(values) == 8*2*M
        x, y, b, v = min(values, key=lambda row: F(*row[:2]))
        u, w, c, r = min(values, key=lambda row: row[0]-row[1])
        print(len(values), 'lifts, min ratio', x, '/', y, 'at', (b, v),
              'min slack', u-w, 'at', (c, r))
    assert 50*tail_max <= 51*TOP*10**9
    assert 50*1000*landing_min >= 51*TOP*DEN
    print('Maximum scaled tail', tail_max, 'minimum scaled landing mass', landing_min)
    print('New coefficients', new[1:])
    print('Packed', hex(sum(n << (20*j) for j, n in enumerate(new))))


def check_seeds(weights):
    # Truncate 2 atanh(1/3), 2 atanh(1/2), bounding the latter tail from above.
    a = sum(F(2, k*3**k) for k in range(1, 14, 2))
    b = sum(F(2, k*2**k) for k in range(1, 14, 2)) + F(8, 3*15*2**15)
    assert F('10.46')*a > F('7.25')
    assert F('10.46')*(a-b-F(1, 1999)) > 2-F('6.249')
    assert F('10.46')*(2*a-b) > 3
    assert F('10.46')*(3*a-b) > 8
    mass = roots = small = 0
    for n in range(1, 1 << 17):
        d = n.bit_length()-1
        t, u = 0, n
        while u != 1 and 4*t <= 29*d:
            u = 3*u+1 if u%2 else u//2
            t += 1
        if u == 1 and 4*t <= 29*d:
            small += 1
            if n > 1000 and n%6 in (1, 5):
                y = 3*n+1
                if y//(y & -y) < 1000:
                    b = max(b for b in range(8) if 1000*8**b <= n*5**b
                            and 1000*t+6249*b <= 7250*d)
                    mass += weights[b][n%M] * floor_ratio(1, n, den=10**12)
                    roots += 1
        if n == (2 << d)-1:
            assert (10*small)**Q >= 1 << ((d+2)*P)
    assert (10*small)**Q >= 1 << (21*P)
    assert 568**Q * 2**P < 1000**Q
    assert F(50*mass, 51*TOP*10**12)*sum(F(568, 1000)**i for i in range(5)) > F(1, 10)
    print('Seeds', roots, 'scaled mass', mass, 'quick starts below 2^17', small)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    weights, coefficients = read_table(sys.argv[1])
    verify(weights, coefficients)
    check_seeds(weights)
