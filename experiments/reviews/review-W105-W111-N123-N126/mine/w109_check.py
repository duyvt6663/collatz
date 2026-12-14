"""Independent checks of W109: the parity identities, the contraction constants, and the classification of
winner sets on finite endpoints whose minimum-height bits have runs of >= 5 ones and zero strings of length 1-2."""
import random
from fractions import Fraction as F
from engine import winners, realize, T

def word(y, n):
    b = ''
    for _ in range(n):
        b += str(y & 1); y = T(y)
    return b, y

# (a) identities, by plain iteration, for every u = 31 mod 32 below 2^22 and some huge u
cnt = 0
us = list(range(31, 1 << 22, 32)) + [(1 << k) - 1 for k in (64, 200, 1001)] + [random.getrandbits(300) * 32 + 31 for _ in range(200)]
for u in us:
    w1, y1 = word(4*u + 5, 6)
    w2, y2 = word(4*u - 1, 7)
    _, t5 = word(u, 5)
    assert w1 == '101010', (u, w1)
    assert w2 == '1101101' and y2 == (243*u + 19)//32 == t5 - 6
    assert word(u, 5)[0] == '11111'
    assert word(2*u - 1, 2) == ('10', (3*u + 1)//2 - 1)
    if u % 3 == 0:
        assert sorted(m for m in range(4*u - 4, 4*u + 7) if m % 3 == 2) == [4*u - 4, 4*u - 1, 4*u + 2, 4*u + 5]
    cnt += 1
print('identities 101010, 1101101, T^7(4u-1)=T^5(u)-6, T^2(2u-1)=T(u)-1 on', cnt, 'values of u = 31 mod 32')

# (b) contraction: worst case of R_j - 3 over long random run sequences (>=5 ones, 1-2 zeros), exact rationals
def excess(units, tail):
    s = F(tail)
    for ones, zeros in reversed(units):
        for _ in range(zeros): s = 2*s + 4
        for _ in range(ones): s = s * F(2, 3)
    return s
worst = max(excess([(random.randint(5, 7), random.randint(1, 2)) for _ in range(60)], 0) for _ in range(300))
fixed = excess([(5, 2)] * 200, 0)
print('R-3 worst over 300 random sequences', float(worst), '; all (5 ones, 00) units ->', float(fixed), '; 384/115 =', 384/115)
fixed3 = excess([(3, 1)] * 200, 0)
print('isolated zeros, runs of 3 ones ->', float(fixed3), '; 32/11 =', 32/11)

# (c) finite-endpoint classification
random.seed(109)
stats = dict(dates=0, one_unique=0, one_total=0, pair=0, pair_total=0, triple=0, triple_total=0, marks_ok=0, marks_total=0, bmatch=0)
bad = []
for trial in range(40):
    bits = []
    for _ in range(random.randint(5, 8)):
        bits += [1] * random.randint(5, 7) + [0] * random.randint(1, 2)
    bits += [1] * 6 + [1]
    x = realize(bits, 1, random.randint(0, 10**6))
    N = len(bits) - 1
    path = [x]
    for _ in range(N): path.append(T(path[-1]))
    assert path[N] & 1
    best, M = winners(path[N], N)
    Md = {i: M[N-i] for i in range(N+1)}
    b = {i: best[N-i] - best[N-i-1] for i in range(N)}
    margin = 12
    for i in range(N - margin):
        stats['dates'] += 1
        stats['bmatch'] += b[i] == bits[i]
        if b[i] == 1:
            stats['one_total'] += 1; stats['one_unique'] += len(Md[i]) == 1
            if len(Md[i]) != 1: bad.append(('one', trial, i, sorted(Md[i])))
            stats['marks_total'] += 1
            mark = min(Md[i+1]) % 3 != 2
            before_double = i + 2 < N and b[i+1] == 0 and b[i+2] == 0
            stats['marks_ok'] += mark == before_double
            if mark != before_double: bad.append(('mark', trial, i))
        # run start j: b[j]=1, b[j-1]=0, followed by >=5 ones
        j = i
        if j >= 1 and b[j] == 1 and b[j-1] == 0 and all(b[j+k] == 1 for k in range(5)) and len(Md[j]) == 1:
            u, = Md[j]
            stats['pair_total'] += 1; stats['pair'] += Md[j-1] == {2*u, 2*u+1}
            if Md[j-1] != {2*u, 2*u+1}: bad.append(('pair', trial, j, u, sorted(Md[j-1])))
            if j >= 2 and b[j-2] == 0:
                Mt = Md[j-2]
                claim = ({4*u, 4*u+1, 4*u+2} <= Mt and {m for m in Mt if m % 2 == 0} == {4*u, 4*u+2}
                         and {m for m in Mt if m % 3 == 2} == {4*u+2})
                stats['triple_total'] += 1; stats['triple'] += claim
                if Mt != {4*u, 4*u+1, 4*u+2}:
                    extra = sorted(Mt - {4*u, 4*u+1, 4*u+2})
                    bad.append(('extra winner at first zero', trial, j, 'u mod 3 =', u % 3, 'extra - 4u:', [e - 4*u for e in extra],
                                'extra mod 3:', [e % 3 for e in extra], 'claims hold:', claim))
print(stats)
print('triple: W109 claims (contains 4u..4u+2, even members exactly 4u,4u+2, only 4u+2 is 2 mod 3) hold in', stats['triple'], 'of', stats['triple_total'])
print('notes', bad[:10])
