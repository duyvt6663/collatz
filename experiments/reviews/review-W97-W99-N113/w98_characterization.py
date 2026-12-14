"""Referee: integer test of W98's characterization (all deficits d_i zero  <=>  no adjacent even
inputs and no contiguous block of whole gaps with a faster equal-odd-count inverse route).
d_i is computed from the definition: the maximum odd count over ALL backward paths of length N-i
from the actual endpoint (breadth-first over the actual predecessor tree), minus the actual count."""
import random
T = lambda x: (3 * x + 1) // 2 if x & 1 else x // 2

def best_levels(X, D):
    level = {X: 0}; best = [0]
    for _ in range(D):
        nxt = {}
        for x, c in level.items():
            if nxt.get(2 * x, -1) < c: nxt[2 * x] = c
            if x % 3 == 2:
                y = (2 * x - 1) // 3
                if nxt.get(y, -1) < c + 1: nxt[y] = c + 1
        level = nxt; best.append(max(level.values()))
    return best

def realize(bits, high=60):
    u = 1 | (random.getrandbits(high) << 1) if high else 1
    u = u & ~((1 << len(bits)) - 1) | 1        # random high part, low bits lifted below
    for j in range(1, len(bits)):
        y = u
        for _ in range(j): y = T(y)
        if (y & 1) != bits[j]: u += 1 << j
    return u

FORB = ['2121212222121221', '2121211222222221', '2121212222121222', '2121211222222222']
def gaps_to_bits(g): 
    b = []
    for c in g: b += [1] + [0] * (int(c) - 1)
    return b

random.seed(11)
stats = {'paths': 0, 'all_zero': 0, 'cond1_fail': 0, 'cond2_fail_only': 0}
for trial in range(220):
    kind = trial % 4
    if kind == 0:   # random gap words in {1,2}
        g = ''.join(random.choice('12') for _ in range(22))
    elif kind == 1: # a forbidden word embedded in random {1,2} context
        f = random.choice(FORB); pre = ''.join(random.choice('12') for _ in range(random.randrange(0, 4)))
        g = pre + f + ''.join(random.choice('12') for _ in range(random.randrange(0, 3)))
    elif kind == 2: # Sturmian-like words with the critical proportions (no forbidden word possible)
        off = random.randrange(10**6)
        g = ''.join(str(((j + 1) * 217976794617) // 137528045312 - (j * 217976794617) // 137528045312) for j in range(off, off + 22))
    else:           # unrestricted parities after an odd start
        g = None
    bits = gaps_to_bits(g) if g else [1] + [random.getrandbits(1) for _ in range(33)]
    bits = bits[:36]
    u = realize(bits)
    xs = [u]
    for _ in range(len(bits)): xs.append(T(xs[-1]))
    n = len(bits)
    assert [x & 1 for x in xs[:n]] == bits
    best = best_levels(xs[n], n)
    suffix_odd = [sum(bits[i:]) for i in range(n)]
    d = [best[n - i] - suffix_odd[i] for i in range(n)]
    assert min(d) >= 0 and d[-1] >= 0
    assert all(abs(d[i] - d[i + 1]) <= 1 for i in range(n - 1))
    all_zero = all(v == 0 for v in d)
    cond1 = all(not (bits[i] == 0 and bits[i + 1] == 0) for i in range(n - 1))
    bounds = [i for i in range(n) if bits[i] == 1] + [n]       # gap boundaries (odd inputs) and the end
    cond2 = True
    cache = {}
    for qi, q in enumerate(bounds):
        if q == 0: continue
        if q not in cache: cache[q] = best_levels(xs[q], q)
        for p in bounds[:qi]:
            r = sum(bits[p:q])
            if cache[q][q - p - 1] >= r: cond2 = False
    assert all_zero == (cond1 and cond2), (bits, d, cond1, cond2)
    stats['paths'] += 1; stats['all_zero'] += all_zero
    stats['cond1_fail'] += (not cond1); stats['cond2_fail_only'] += (cond1 and not cond2)
    if kind == 1:   # the forbidden block forces a positive deficit
        assert not all_zero
print(stats)
print('characterization held on every path; deficits nonnegative and change by at most one per date')
