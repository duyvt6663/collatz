
from itertools import product
from fractions import Fraction as F
from cycles import window_deficit, P, Q
def brute(length, target, amax):
    total = 0
    cuts = sorted({(-i * P) % Q for i in range(length + 1)}) + [Q]
    for z, w in zip(cuts, cuts[1:]):
        width = F(44247 * 2**60 * (7 * (w-z) + 50), 5 * Q)
        for word in product(range(1, amax+1), repeat=length):
            cost = 0
            for i in range(1, length + 1):
                turns, phase = divmod(z + i*P, Q)
                h = turns - sum(word[:i])
                if h < 0: break
                cost += int(16*(1-F(1, 2**h))/(1+F(phase+w-z,Q)))
            else:
                total += max(0, target-cost)*(1+int(width / 2**(sum(word)+1)))
    return total
for L,T in ((5,16),(6,20)):
    print(L,T, window_deficit(L,T), brute(L,T,5), brute(L,T,8))
