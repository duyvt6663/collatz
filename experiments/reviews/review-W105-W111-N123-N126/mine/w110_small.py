"""Reduced-scale independent check of W110: minimum seed for k <= 6 blocks by exhaustive enumeration with my own
affine composition (no inverse maps, no split), then plain forward verification; plus a forward check of the 2^973 witness."""
from itertools import product
X, Y = '1112222', '11112222222'
G = [X*i + Y + X*(6-i) for i in range(7)]
def bits_of(gw): return [b for t in gw for b in [1] + [0]*(int(t)-1)]
def affine(bits):
    a = D = 0
    for l, e in enumerate(bits):
        D = 3**e * D + e * (1 << l); a += e
    return a, len(bits), D
blk = [affine(bits_of(g)) for g in G]
assert all((a, l) == (53, 84) for a, l, _ in blk)
def compose(u, v):                    # word u then word v
    au, lu, Du = u; av, lv, Dv = v
    return au + av, lu + lv, 3**av * Du + (1 << lu) * Dv
def seed(ws):
    a, l, D = blk[ws[0]]
    for i in ws[1:]: a, l, D = compose((a, l, D), blk[i])
    mod = 1 << (l + 1)                # odd endpoint: 3^a x + D = 2^l (2j+1)
    return ((1 << l) - D) * pow(3**a, -1, mod) % mod or mod
def forward(x, word):
    for d in word:
        for t in G[d]:
            assert x & 1
            x = 3*x + 1
            for _ in range(int(t)): assert x % 2 == 0; x //= 2
    assert x & 1
    return x
for k in range(1, 7):
    best = min((seed(ws), ws) for ws in product(range(7), repeat=k))
    forward(best[0], best[1])
    print(k, 'min seed bits', best[0].bit_length() - 1, 'word', ''.join(map(str, best[1])),
          'expected ~', round(84*k + 1 - k*2.807, 1))
w = [int(c) for c in '025266652220']
x = seed(w)
forward(x, w)
print('12-block witness: 2^973 <= x < 2^974:', 1 << 973 <= x < 1 << 974, '; contains 6->0:', any(a == 6 and b == 0 for a, b in zip(w, w[1:])),
      '; heuristic minimum ~ 2^(1009 - 12 log2 7) = 2^%.1f' % (1009 - 12*2.807354922))
