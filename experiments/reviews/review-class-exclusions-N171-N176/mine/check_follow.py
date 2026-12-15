"""How long can a SMALL positive integer imitate a structured parity word?
For a word w and length L the starting residue is unique mod 2^L (k odd), so the least positive seed that follows
w for L steps is r_L = residue(w[:L]) (or 2^L if r_L = 0).  'Excess' = L - bitlength(r_L): the number of steps a
seed follows w beyond its own bit length.  N171/N173/N176/N186 predict: for aperiodic structured (linear-complexity)
words the excess stays o(L) and no positive integer follows the whole word; for eventually periodic words that come
from a cycle the seed stabilizes (excess grows like L).  Run for 3x+1, the mirror 3x-1 and 5x+1."""
import math, random
from common import *

def excess_profile(w, k, c, checkpoints):
    out = []
    x, A, Dv, j = 0, 1, 0, 0
    best = 0
    for b in w:
        val = A*x + Dv
        cur = (val >> j) & 1
        if cur != b: x += 1 << j
        if b: A, Dv = k*A, k*Dv + c*(1 << j)
        j += 1
        seed = x if x > 0 else (1 << j)
        best = max(best, j - seed.bit_length())
        if j in checkpoints: out.append((j, j - seed.bit_length(), best))
    return out, x

L = 3000
cps = {100, 300, 1000, 3000}
words = {
    'fibonacci': fibonacci_word(L), 'thue-morse': thue_morse(L), 'period-doubling': period_doubling(L),
    'rudin-shapiro': rudin_shapiro(L), 'mechanical slope log_3 2': mechanical(L, math.log(2)/math.log(3), 0.1),
    'mechanical slope 0.7': mechanical(L, 0.7, 0.2),
}
random.seed(7)
for (k, c, cyc) in [(3, 1, [1, 0]), (3, -1, [1, 1, 0]), (5, 1, [1, 1, 0, 0, 0])]:
    name = f"{k}x{'+' if c > 0 else '-'}1"
    print(f"== map {name}")
    for wn, w in list(words.items()) + [('random', [random.randint(0, 1) for _ in range(L)]),
                                        ('cycle word (period %d)' % len(cyc), (cyc*L)[:L])]:
        prof, x = excess_profile(w, k, c, cps)
        print(f"   {wn:26s} " + "  ".join(f"L={a}: excess {e:4d} (max so far {m:4d})" for a, e, m in prof))
    # sanity: the cycle word's seed is the cycle point
    _, x = excess_profile((cyc*L)[:L], k, c, cps)
    print(f"   cycle word seed residue = {x if x < 10**6 else 'large'}")
