"""Referee: independent check of W98's periodic prescription (1,430 factors, lengths 1..52).
Factors are taken as windows of the actual sequence t_j = floor((j+1)N/A) - floor(jN/A)
starting at indices -i (i = 0..k), i.e. where the line jN/A passes a lattice point; completeness
is cross-checked on 3,000 random windows. Each factor (backward order) is realized by an actual
integer path built by 2-adic lifting; the backward tree of the actual endpoint is searched for a
route with k odd steps in at most (time - 1) steps."""
import random, sys
sys.setrecursionlimit(10000)
N, A = 217976794617, 137528045312
t = lambda j: ((j + 1) * N) // A - (j * N) // A
T = lambda x: (3 * x + 1) // 2 if x & 1 else x // 2

def realize(forward_gaps):
    bits = []
    for g in forward_gaps: bits += [1] + [0] * (g - 1)
    u = 1
    for j in range(1, len(bits)):
        y = u
        for _ in range(j): y = T(y)
        if (y & 1) != bits[j]: u += 1 << j
    y = u
    for b in bits:
        assert (y & 1) == b; y = T(y)
    return u, y, len(bits)

def faster(x, need, left):
    if need == 0: return True
    if need > left: return False
    r = x % 3
    if r == 0: return False
    if r == 2 and faster((2 * x - 1) // 3, need - 1, left - 1): return True
    if r == 1 and need + 1 > left: return False
    return faster(2 * x, need, left - 1)

random.seed(3)
tested = 0
for k in range(1, 53):
    facs = {tuple(t(j) for j in range(-i, -i + k)) for i in range(k + 1)}
    assert len(facs) == k + 1
    for _ in range(3000 // 52 + 1):
        j0 = random.randrange(A)
        assert tuple(t(j) for j in range(j0, j0 + k)) in facs
    for w in facs:                       # w is in backward order (w[0] is the gap next to the endpoint)
        u, X, time = realize(list(reversed(w)))
        assert time == sum(w)
        assert not faster(X, k, time - 1), (k, w)
        # residue-only dependence: same answer at a much larger endpoint in the same class mod 3^k
        assert not faster(X + 3**k * random.randrange(1, 2**64), k, time - 1)
        tested += 1
print('factors tested', tested, '(all attain the least time for their odd count)')
# The 52/53 arithmetic used in W98
print('min time of 52 gaps', min(sum(t(j) for j in range(j0, j0+52)) for j0 in range(-52, 1)),
      ' min time of 53 gaps', min(sum(t(j) for j in range(j0, j0+53)) for j0 in range(-53, 1)))
print('gap counts: ones', 2*A - N, 'twos', N - A, 'max run of 2s in factors of length 60:',
      max(max(len(r) for r in ''.join(map(str, (t(j) for j in range(j0, j0+60)))).split('1')) for j0 in range(-60, 1)))
