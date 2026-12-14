"""Independent combinatorial checks for the gap-word counts in N141 and N142.
Words are read in reversed time (letter 1 = the gap ending at the counted odd input y).
Letters: 1 = gap of one step, 2 = gap of two steps.  An occurrence of 2222 is counted with overlaps.
Run: python3 -I indep_words.py
"""
import math, re, itertools, time
from fractions import Fraction as Fr
T0 = time.time()
LOG2_3 = math.log2(3)
p = 2 - LOG2_3

def occ_count(w):
    return sum(1 for i in range(len(w) - 3) if w[i:i+4] == '2222')

# ---------------------------------------------------------------- (a) renewal weights, exact rationals
t, v = Fr(3, 2), Fr(16, 195)
# state: (trailing twos 0..4, occurrences so far 0/1); weight v^{#ones} t^{len}
def weight_sums(K):
    cur = {(0, 0): Fr(1)}
    A, B = [], []
    for j in range(1, K + 1):
        nxt = {}
        for (run, oc), w in cur.items():
            # letter 1
            key = (0, oc); nxt[key] = nxt.get(key, 0) + w * v * t
            # letter 2
            nr = run + 1; noc = oc + (1 if nr >= 4 else 0)
            if noc <= 1:
                key = (min(nr, 4), noc); nxt[key] = nxt.get(key, 0) + w * t
        cur = nxt
        A.append(sum(w for (r_, oc), w in cur.items() if oc == 0))
        B.append(sum(w for (r_, oc), w in cur.items()))
    return A, B
A, B = weight_sums(300)
maxA = max(A); maxB_ratio = max(B[j - 1] / (j + 1) for j in range(1, 301))
print('(a) max_j sum_{avoiding} v^o t^j =', float(maxA), ' (proof: bounded, <= t^3 * 4 =', float(4 * t**3), ')')
print('    max_j sum_{<=1 occ} v^o t^j /(j+1) =', float(maxB_ratio))
assert maxA <= 4 * t**3

# ---------------------------------------------------------------- (b),(c) counts with the ones constraint
C0 = (-math.log(1.5) - p * math.log(16 / 195)) / math.log(3)
U = (math.log(1.7) - p * math.log(0.7)) / math.log(3)
Dd = math.log(0.7 / (16 / 195)) / math.log(3)
def counts(k):
    """returns (#words with <=1 occ and o_k <= pk+10,
                #exception words: o_k<=pk+10 and some prefix i<k with <=1 occ and p*i-o_i >= 0.01k,
                #remaining words with >=2 occurrences that are charged to a merger)"""
    cap = p * k + 10
    # state: (run 0..4, oc 0/1/2(=>=2), ones, flag)
    cur = {(0, 0, 0, 0): 1}
    for i in range(k):
        nxt = {}
        for (run, oc, o, fl), c in cur.items():
            # flag test on the prefix of length i (before reading letter i+1); i<k
            fl2 = fl or (oc <= 1 and p * i - o >= 0.01 * k)
            for letter in (1, 2):
                if letter == 1:
                    st = (0, oc, o + 1, fl2)
                else:
                    nr = run + 1; noc = min(2, oc + (1 if nr >= 4 else 0))
                    st = (min(nr, 4), noc, o, fl2)
                if st[2] > cap: continue
                nxt[st] = nxt.get(st, 0) + c
        cur = nxt
    one = sum(c for (run, oc, o, fl), c in cur.items() if oc <= 1)
    exc = sum(c for (run, oc, o, fl), c in cur.items() if oc == 2 and fl)
    rest = sum(c for (run, oc, o, fl), c in cur.items() if oc == 2 and not fl)
    return one, exc, rest
print('(b,c)   k   log3(N1)/k  N1/(k 3^{C0 k})   log3(Exc)/k  Exc/(k^2 3^{(U-D/100)k})  charged-to-merger')
for k in [50, 100, 200, 300, 400, 500]:
    one, exc, rest = counts(k)
    r1 = one / (k * 3 ** (C0 * k))
    r2 = exc / (k * k * 3 ** ((U - Dd / 100) * k)) if exc else 0.0
    print(f'      {k:4d}  {math.log(one, 3)/k:.4f}     {r1:.3e}        {math.log(max(exc,1), 3)/k:.4f}       {r2:.3e}           {rest}')
    assert r1 < 1 and r2 < 1

# ---------------------------------------------------------------- (d) entropy of 2222-avoiding words at ones fraction p
def avoid_fixed_ones(k):
    o_target = round(p * k)
    cur = {(0, 0): 1}
    for i in range(k):
        nxt = {}
        for (run, o), c in cur.items():
            if o + 1 <= o_target:
                nxt[(0, o + 1)] = nxt.get((0, o + 1), 0) + c
            if run < 3:
                nxt[(run + 1, o)] = nxt.get((run + 1, o), 0) + c
        cur = nxt
    return sum(c for (run, o), c in cur.items() if o == o_target)
print('(d) growth of 2222-avoiding words with round(pk) ones; N141 says v = 0.5224783 (log3 base)')
for k in [100, 200, 400, 800]:
    c = avoid_fixed_ones(k)
    print(f'      k={k:4d}  log3(count*sqrt k)/k = {(math.log(c,3)+0.5*math.log(k,3))/k:.5f}')
def all_fixed_ones(k):
    o = round(p * k); return math.comb(k, o)
for k in [400, 800]:
    print(f'      unconstrained k={k}: log3(count*sqrt k)/k = {(math.log(all_fixed_ones(k),3)+0.5*math.log(k,3))/k:.5f}  (s = 0.6177244)')

# ---------------------------------------------------------------- (e) the second backwards occurrence, exhaustively
N136 = re.compile(r'0101010(1+)01$')
def forward_bits(gaps):
    # gaps in forward order; bits of the odd inputs and evens, ending with the terminal odd input
    return ''.join('1' + '0' * (g - 1) for g in gaps) + '1'
checked = 0
for K in range(4, 21):
    for w in itertools.product('12', repeat=K):
        w = ''.join(w)
        if occ_count(w) < 2: continue
        # longest prefix with at most one occurrence
        j = max(i for i in range(K + 1) if occ_count(w[:i]) <= 1)
        assert j < K
        assert w[j-3:j+1] == '2222'                       # letters j-2..j+1 (1-based) form the second occurrence
        m = w.find('2222') + 1                             # first occurrence starts at letter m (1-based)
        assert m <= j - 3
        # next length-two gap after the second occurrence in forward time = largest index < j-2 with letter 2
        istar = max(i for i in range(1, j - 2) if w[i-1] == '2')
        assert istar >= m and all(w[i-1] == '1' for i in range(istar + 1, j - 2))
        assert istar - 1 <= j                              # terminal odd input is a controlled position
        fwd = list(reversed(w[istar-1:j+1]))               # forward gaps from the start of the 2nd occurrence to letter istar
        bits = forward_bits([int(g) for g in fwd])
        mm = N136.search(bits[1:])                         # drop the odd input that opens the first two-gap
        assert mm and mm.start() == 0, (w, bits)
        checked += 1
print(f'(e) second-occurrence lemma: {checked} reversed words of length 4..20 with >=2 occurrences; all match 0101010 1^k 01 with k>=1')
print(f'done in {time.time()-T0:.1f}s')
