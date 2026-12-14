"""Independent checks of N140: constants, the record <-> N136 pattern, reconstruction, residues."""
import math, random, re, itertools
from math import log

# 1. Constants, recomputed with floats from scratch
q = log(2)/log(3); p = 2 - log(3)/log(2); r = 1 - p
assert abs(1/(1+r) - q) < 1e-15                 # gap lengths 1,2 with ones-density q
H = -p*log(p) - r*log(r)
def G(t): return p*log(1+t+t*t+t**3) - r*log(t)
g93 = G(0.93)
# best t by golden section on (0,1)
lo, hi = 0.05, 0.999
for _ in range(200):
    a, b = lo + 0.382*(hi-lo), lo + 0.618*(hi-lo)
    if G(a) < G(b): hi = b
    else: lo = a
tb = (lo+hi)/2; gb = G(tb)
print(f"q={q:.9f} p={p:.9f} r={r:.9f}")
print(f"H(p,r) = {H:.9f} nats;  G(0.93) = {g93:.9f};  best t = {tb:.6f}, G = {gb:.9f}")
for P in (1.6, 1.7):
    print(f"P={P}: sigma >= q(log3/P - H) = {q*(log(3)/P - H):.6f};  zero-entropy record: sigma >= q(log3/P - G) = {q*(log(3)/P - g93):.6f} (best t: {q*(log(3)/P - gb):.6f})")
print(f"sigma=0, P=1.7: h_C >= {(log(3)/1.7 - g93)/r:.6f} (best t: {(log(3)/1.7 - gb)/r:.6f})")
print(f"continuous winner, zero-entropy record: P >= log3/G = {log(3)/g93:.6f} (best t: {log(3)/gb:.6f})")
print(f"continuous winner, no record hypothesis: P >= log3/H = {log(3)/H:.6f}")
print(f"N139 floor for any escape: P >= 1/alpha = {1/(-q*math.log2(q)-(1-q)*math.log2(1-q)):.6f}")
assert q*(log(3)/1.6 - H) > 0.005 and q*(log(3)/1.7 - g93) > 0.045
assert (log(3)/1.7 - g93)/r > 0.123 and log(3)/g93 > 1.9139

# 2. Record bit (gap rule) == N136 second pattern, on every zero-isolated word up to length 24
def words(n):
    # binary words starting with 1 with no '00'
    out = ['1']
    for _ in range(n-1):
        out = [w+'1' for w in out] + [w+'0' for w in out if w[-1] == '1']
    return out
pat = re.compile(r'0101010(1+)01$')
checked = ones = 0
for n in range(2, 25):
    for w in words(n):
        if w[-1] != '1': continue
        pos = [i for i, c in enumerate(w) if c == '1']
        gaps = [pos[i+1]-pos[i] for i in range(len(pos)-1)]
        twos = [i for i, g in enumerate(gaps) if g == 2]
        J = len(twos)                      # occasion index of the last gap if it is a two
        if not gaps or gaps[-1] != 2: continue
        jth = twos[-2] if J >= 2 else None  # previous two
        rec = 0
        if J >= 5:
            i = jth
            rec = int(i >= 3 and gaps[i-1] == gaps[i-2] == gaps[i-3] == 2)
        m = pat.search(w)                  # bits ending just before the meeting r = len(w)
        assert rec == (m is not None), (w, rec)
        checked += 1; ones += rec
print(f"record rule == N136 pattern 0101010 1^k 01 on {checked} (word, occasion) pairs; {ones} positives")

# 3. Reconstruction: delete marked twos (not among the window's first three twos), runs <= 3, unique inverse
def marks(ctx, win):
    full = ctx + win; out = []
    for i in range(len(ctx), len(full)):
        if full[i] == 2:
            out.append(int(i >= 3 and full[i-1] == full[i-2] == full[i-3] == 2))
    return out
def compress(ctx, win):
    bits = marks(ctx, win); kept = []; k = 0; J = 0
    for s in win:
        if s == 2:
            if k >= 3 and bits[k]: J += 1; k += 1; continue
            k += 1
        kept.append(s)
    return bits, tuple(kept), J
def expand(bits, kept):
    out = []; k = 0; it = iter(kept)
    # rebuild: walk the kept word, re-inserting each deleted two right after the preceding two
    kept = list(kept); i = 0
    while k < len(bits) or i < len(kept):
        if k < len(bits) and k >= 3 and bits[k]:
            out.append(2); k += 1; continue
        s = kept[i]; i += 1; out.append(s)
        if s == 2: k += 1
    return tuple(out)
def maxrun(w):
    best = cur = 0
    for s in w:
        cur = cur+1 if s == 2 else 0; best = max(best, cur)
    return best
n_pairs = 0
for L in range(1, 13):
    seen = {}
    for ctx in itertools.product((1, 2), repeat=3):
        for win in itertools.product((1, 2), repeat=L):
            bits, kept, J = compress(list(ctx), list(win))
            assert maxrun(kept) <= 3
            assert expand(bits, kept) == tuple(win)
            key = (tuple(bits), kept)
            assert seen.setdefault(key, win) == win      # injective across contexts too
            n_pairs += 1
print(f"reconstruction unique and runs<=3 on {n_pairs} (context, window) pairs, L<=12")

# 4. A k-gap word fixes the terminal odd integer modulo 3^k
def T(x): return (3*x+1)//2 if x & 1 else x//2
random.seed(5)
for _ in range(3000):
    y = random.randrange(1, 2**300) | 1
    k = random.randrange(1, 60)
    z, G_, gaps = y, 0, []
    for _ in range(k):
        z = T(z); g = 1
        while z % 2 == 0: z //= 2; g += 1
        gaps.append(g); G_ += g
    # residue from gaps only: run the affine maps on y = 0
    num, s = 0, 0                     # numerator recursion: num' = 3 num + 2^(sum of earlier gaps)
    for g in gaps: num = 3*num + 2**s; s += g
    assert (2**G_ * z - 3**k * y) == num
    assert z % 3**k == num * pow(2, -G_, 3**k) % 3**k
print("terminal residue mod 3^k determined by the gaps: 3000 random cases")

# 5. Switch accounting: a switch edge lies in at most k of the k-gap windows
for _ in range(200):
    gaps = [random.choice((1, 2)) for _ in range(300)]
    pos = [0]
    for g in gaps: pos.append(pos[-1]+g)
    k = random.randrange(1, 40)
    e = random.randrange(0, pos[-1])           # switch on edge e -> e+1
    hit = sum(1 for s in range(len(gaps)-k+1) if pos[s] <= e < pos[s+k])
    assert hit <= k
print("each switch edge meets at most k windows")

# 6. Sign test: on the 3n-1 cycle 5 -> 7 -> 10 the bits are periodic, so k-gap words repeat
def U(x): return (3*x-1)//2 if x & 1 else x//2
x, b = 5, []
for _ in range(60): b.append(x & 1); x = U(x)
print("3n-1 cycle 5,7,10 bits:", ''.join(map(str, b[:12])), "... distinct 6-gap words:",
      len({tuple(b[i:i+9]) for i in range(0, 48, 3)}))
