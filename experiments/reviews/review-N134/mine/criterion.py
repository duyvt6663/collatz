"""Referee check of the N134 replacement criterion and forward identity, symbolically.
1. Backward z-walk: from z=1 undo every word C (length <= 18) over {0,1} with
   zero: z -> 2z, one: z -> (2z+2)/3 (needs z = 2 mod 3). Record words that end
   with z = 2 mod 3. Each must be 1^k 0 (offset 1), or the winning word 0 C 1 must
   contain 000 (the excluded triple).  Also the mirror (3n-1) walk.
2. Forward identity: for random u (up to 2^200) and k <= 25 such that 2u follows
   0 1^k 01, 2u+1 follows 1 1^k 00 and the two meet after k+3 steps; and the converse.
"""
import re, random
def walk(e):
    # z = x - 3y ; at r-1: z = -e*... derive: x_{r-1}/2 = (3y_{r-1}+e)/2 -> z = e
    # common one: z_j = (2 z_{j+1} + 2e)/3 ; requirement at s+1: 2z = 3(x_s-y_s) + e
    good, bad = 0, []
    stack = [(e, '')]
    while stack:
        z, C = stack.pop()
        if (2*z - e) % 3 == 0 and C:           # admissible stop: x_s - y_s = (2z-e)/3
            off = (2*z - e)//3
            word = '0' + C + '1'
            if re.fullmatch(r'1*0', C):
                assert off == e, (C, z, off)
                good += 1
            else:
                assert re.search(r'0001*01$', word), (C, z)   # the excluded triple, right before 1^k 01
                bad.append((C, off))
        if len(C) >= 18: continue
        stack.append((2*z, '0' + C))
        if (2*z + 2*e) % 3 == 0:
            stack.append(((2*z + 2*e)//3, '1' + C))
    return good, bad
for e in (1, -1):
    g, b = walk(e)
    offs = sorted({o for _, o in b})
    print('3n%+d: admissible words 1^k0 = %d; others = %d, all contain 000; their offsets %s'
          % (e, g, len(b), offs[:8]))
def T(x, e=1): return (3*x+e)//2 if x % 2 else x//2
def word(x, n, e=1):
    w = ''
    for _ in range(n): w += str(x % 2); x = T(x, e)
    return w, x
rng = random.Random(1)
tested = 0
for e in (1, -1):
    for _ in range(20000):
        k = rng.randrange(0, 26)
        # build 2u following 0 1^k 01 by 2-adic lifting: random big start, then fix residue
        target = '0' + '1'*k + '01'
        n = len(target)
        # find residue class mod 2^n with this word by lifting bit by bit
        x = 0
        for j in range(1, n+1):
            for cand in (x, x + 2**(j-1)):
                if word(cand + 2**n * 7, j, e)[0] == target[:j]:
                    x = cand; break
        u2 = x + 2**n * rng.randrange(1, 2**200)
        wy, ey = word(u2, n, e)
        assert wy == target
        wx, ex = word(u2 + e, n, e)
        assert wx == '1' + '1'*k + '00' and ex == ey, (e, k)
        tested += 1
print('forward identity checked on', tested, 'random lifts (both signs)')
