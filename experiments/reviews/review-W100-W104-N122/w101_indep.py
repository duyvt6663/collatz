"""Independent checks of W101's identities, for 3n+1 and (in mirrored form) for 3n-1,
and of its local bit laws on finite endpoints (b read in forward date order)."""
import random
from tree import T, layers, exact_winners

def adv(x, n, sign):
    o = 0
    for _ in range(n):
        o += x & 1; x = T(x, sign)
    return x, o

def lemma(u, sign):
    # 3n+1: k = v2(u+1); mirror: k = v2(u-1)
    v = u + sign
    k = (v & -v).bit_length() - 1
    z, o = adv(u, k, sign)
    assert o == k and z % 2 == 0
    if z % 4 == 0:      # then u and its even neighbour u - sign merge in k+2 steps: excluded case
        assert adv(u - sign, k+2, sign) == adv(u, k+2, sign)
        return 0
    a, b = adv(2*u, k+3, sign), adv(2*u + sign, k+3, sign)
    assert a == b and a[1] == k+1
    assert adv(4*u, 3, sign) == adv(4*u + sign, 3, sign) == (T(u, sign), 1)
    return 1

random.seed(1)
for sign in (1, -1):
    us = [u for u in range(3, 2**17, 2)] + [random.getrandbits(200) | 1 for _ in range(20000)]
    sec = sum(lemma(u, sign) for u in us)
    print("sign", sign, "lemma checked on", len(us), "odd u; tie case", sec)

# finite b-sequences: forward date order b_i = C_{depth} - C_{depth-1}
pat = {1: {}, -1: {}}
for sign in (1, -1):
    for t in range(60):
        X = random.randrange(10**12, 10**13)
        C, M, _ = exact_winners(X, 40, sign)
        bits = ''.join(str(C[d] - C[d-1]) for d in range(40, 0, -1))   # date order, endpoint last
        # zeros followed by 1 at least 8 dates before the endpoint
        core = bits[:-8]
        for w in ('0001', '000', '1001'):
            pat[sign][w] = pat[sign].get(w, 0) + sum(core[i:].startswith(w) for i in range(len(core)))
print("finite pattern counts (dates >= 8 before endpoint), exact trees:", pat)
