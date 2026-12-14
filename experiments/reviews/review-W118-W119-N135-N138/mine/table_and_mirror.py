"""Independent check of the W118 competitor table, for 3n+1 and its 3n-1 mirror.

For e = +1 (Collatz) and e = -1 (mirror), T_e(x) = (3x+e)/2 on odd x, x/2 on even x.
The mirror table is the negation of the original: u+1 -> u-1, residues 1 <-> 2,
(u-2)/3 -> (u+2)/3, (u-4)/3 -> (u+4)/3, (u-13)/3 -> (u+13)/3, (2u+1)/3 -> (2u-1)/3.
Checks: exhaustive odd u < 2^21 and 20,000 random u < 2^200 for each sign.
Also checks: the 3|u competitor (u-e)/4 route, the length-two neighbour identity
(x -> (3x+e)/4, x+e -> (3x+e)/4 + e) and the y = 7 (mod 9) claim after a gap of four.
"""
import random
from collections import Counter

def T(x, e):
    return (3*x+e)//2 if x % 2 else x//2

def follow(x, n, e):
    c = 0
    for _ in range(n):
        c += x % 2
        x = T(x, e)
    return x, c

def v2(n):
    return (n & -n).bit_length()-1

def table_row(u, e):
    """Return (v, n, excess) predicted by the W118 table (mirrored for e=-1)."""
    g = v2(3*u+e)
    y = (3*u+e) >> g
    r1 = 1 if e == 1 else 2          # 'residue one' in the mirror is residue two
    if u % 3 != r1:                  # row 1
        return (u-2*e)//3, 3, 1, 'row1'
    if g >= 5:
        return (u-13*e)//3, 5, 1, 'row2'
    if g == 4:
        return u+e, 5, 0, 'row5'
    # g == 3
    a, k = y, 0
    while a % 2:
        a = T(a, e); k += 1
    if a % 4 == 0:
        return (u-4*e)//3, 5+k, 1, 'row3'
    return u+e, 5+k, 0, 'row4'

def check(u, e, cnt):
    if u % 3 == 0 or (3*u+e) % 8:
        return
    v, n, exc, row = table_row(u, e)
    assert v > 0
    X, c = follow(u, n, e)
    Xv, cv = follow(v, n, e)
    assert Xv == X and cv == c+exc, (u, e, row)
    # the competitor really differs from u on its first step (it is a different start)
    assert v != u
    if exc == 0:
        # tie rows: (2u+e)/3 is odd, maps to u+e and beats 2u by one
        w = (2*u+e)//3
        assert (2*u+e) % 3 == 0 and w % 2 == 1 and T(w, e) == u+e
        assert follow(w, n+1, e) == (X, c+1) and follow(2*u, n+1, e) == (X, c)
    if row == 'row5':
        y = (3*u+e) >> 4
        assert y % 9 == (7 if e == 1 else 2)
        # two consecutive odd predecessors of y+e, then two doublings: beats u in 4 steps
        w1 = (2*(y+e)-e)//3
        assert (2*(y+e)-e) % 3 == 0 and w1 % 2
        w2 = (2*w1-e)//3
        assert (2*w1-e) % 3 == 0 and w2 % 2
        assert follow(4*w2, 4, e) == (y+e, 2) and follow(u, 4, e) == (y, 1)
    cnt[(e, row)] += 1

def check_mult3(u, e, cnt):
    # odd u divisible by 3 with a gap of at least three loses at u (W119 remark)
    if u % 3 or (3*u+e) % 8:
        return
    w = (u-3*e)//6
    assert w > 0 and w % 2 == 1
    assert follow(2*w, 3, e) == (follow(u, 3, e)[0], 2) and follow(u, 3, e)[1] == 1
    cnt[(e, 'mult3')] += 1

def check_two(x, e, cnt):
    # gap of length exactly two: x -> (3x+e)/4 ; neighbour x+e -> (3x+e)/4 + e, one odd each
    if (3*x+e) % 4 or ((3*x+e)//4) % 2 == 0:
        return
    y = (3*x+e)//4
    assert follow(x, 2, e) == (y, 1) and follow(x+e, 2, e) == (y+e, 1)
    cnt[(e, 'two')] += 1

random.seed(118)
cnt = Counter()
for e in (1, -1):
    for u in range(3, 2**21, 2):
        check(u, e, cnt); check_mult3(u, e, cnt); check_two(u, e, cnt)
    for _ in range(20000):
        u = random.getrandbits(200) | 1
        for d in range(0, 48, 2):
            check(u+d, e, cnt); check_mult3(u+d, e, cnt); check_two(u+d, e, cnt)
for k in sorted(cnt):
    print(k, cnt[k])
print('all table identities hold for both signs')
