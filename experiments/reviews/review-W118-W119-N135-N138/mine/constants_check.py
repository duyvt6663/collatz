"""Exact recomputation of every number in W118 and W119 that does not need the N131 table sums
(those enter only through W117's retained weight, imported here as the author's J and leakage)."""
from fractions import Fraction as F
from math import comb, log

B, N, A = 2075 << 60, 217976794617, 137528045312
def phase(i):
    p = F(3)**i
    while p < 1: p *= 2
    while p >= 2: p /= 2
    return 1/p
G = max(sum(phase(j-i) for j in range(65)) for i in range(65)) / (1 - F(65, 3*B))
print('G =', float(G), ' G < 47.404:', G < F(47404, 1000))

# W117 retained weight (conditional on C2, the second N131 table sum)
R = 1 - F(2**102, 3**65); D = 1 - F(N, 3*B)
C2 = F(1146305826124599, 2**20); C1 = F(1347472347410049, 2**20)
h = R*G/(65*27*D)
# W := 3B(N log2 - A log3) lower bound, with exact rational logs via atanh series
def log_lower(x):
    u = F(x-1, x+1)
    return 2*sum(u**j/j for j in range(1, 221, 2))
W = 3*B*(N*log_lower(2) - A*(log_lower(3) + F(1, 10**60)))
J = R*6449588823 - C2 - (A+65)*h - 65
def leakage(Z):
    tot = F(0)
    for m in range(65):
        for k in range(m+1):
            L = max(B, (Z*2**k*3**m + 4**(m+1) - 1)//4**(m+1))
            if L < 73*B:
                tot += F(comb(m, k)*(1 + (73*B-1-L)//(2*3**m))*B, L)
    return tot
retained = J - leakage(2**99)
print('W117 retained weight =', float(retained))

# W118 low dates: five exceptional heads (four early, one terminal), each <= G
budget = retained - 5*G
n66 = -(-budget // (G+1))           # windows of 66 odd positions, each costing <= G+1
n130 = -(-budget // (2*G))          # windows of 130 odd positions, each costing <= 2G
print('W118 distinct useful dates below 2^103 >=', n66, '(claim: more than 6 million)')
print('W118 dates >= 65 steps apart          >=', n130, '(claim: more than 3.07 million)')
# with the exceptions actually possible (one early head, s = 2; one terminal head)
budget2 = retained - 2*G
print('   with only two exceptional heads:', -(-budget2 // (G+1)), -(-budget2 // (2*G)))

# W118 first count (conditional on C1)
first_mass = R*6449588823 - 65 - F(A-65, 128) - C1
blocks = -(-first_mass // G)
print('N131 blocks >=', blocks, '; W118 odd dates with explicit competitor >=', blocks - 2)

# W119 heights and weights
for r in (1, 2):
    thr = F(32, 3)*F(4, 3)**r
    print('r =', r, ': u >= 7/3 +', thr, 'B; chain weight bound 1 - 3/8 (3/4)^r =', 1 - F(3, 8)*F(3, 4)**r)
print('max over r = 1, 2:', max(1 - F(3, 8)*F(3, 4)**r for r in (1, 2)), '= 101/128 ?', max(1 - F(3, 8)*F(3, 4)**r for r in (1, 2)) == F(101, 128))
# exact weight bound: before-chain 4B/(u-1) and after-chain S_r B/(v-1), with u-1 = (8(4/3)^r (v-1) + 4)/3
for r in (1, 2):
    S = sum(F(3, 4)**i for i in range(r+1))
    # sup over v-1 >= 4B of 4B/(u-1) + S B/(v-1), using u-1 > 8(4/3)^r (v-1)/3
    print('r =', r, ' bound at v-1 = 4B:', F(4*3, 8)*F(3, 4)**r/4 + S/4)
# examples: seeds of W119 (checked again from scratch)
def T(x): return (3*x+1)//2 if x % 2 else x//2
def gaps(seed, m):
    out = []; x = seed
    while len(out) < m:
        assert x % 2
        g = 1; x = T(x)
        while x % 2 == 0: x = T(x); g += 1
        out.append(g)
    return ''.join(map(str, out))
for s, w in [(37675, '12232321'), (13099, '1223241'), (246571, '122322321'), (738091, '12232241'),
             (70368744177665, '2'*22), (29320310074027, '1'+'2'*21+'1')]:
    print(s, gaps(s, len(w)) == w, 'seed mod 3 =', s % 3)
print('70368744177665 = 2^46 + 1:', 70368744177665 == 2**46 + 1, '; its 23rd gap:', gaps(70368744177665, 23)[-1])
