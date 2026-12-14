"""Independent integer checks of the local facts N141/N142 use, for 3n+1 and for the 3n-1 mirror.
(1) N136 second row as used (sufficiency only): if the winner's bits end with 0101010 1^k 01, the rival
    y+5 (3n+1) or y-5 (3n-1) follows 1110100 1^k 00, stays strictly behind, reaches deficit exactly 2,
    and first meets y at the date r right after the final 1.  The rival is equally tall at the start.
(2) a word of k gaps fixes the end value mod 3^k; (3) going back j gaps multiplies by at most 2^{pj - o_j}.
Run: python3 -I indep_witness.py
"""
import random, math
random.seed(20261214)
LOG2_3 = math.log2(3); p = 2 - LOG2_3

def T(x, sgn):
    return (3 * x + sgn) // 2 if x % 2 else x // 2

def with_bits(bits, sgn, extra_bits=200):
    """a positive integer whose first len(bits) parities under T are bits (2-adic lift), made large."""
    y = 0
    for i, b in enumerate(bits):
        z = y
        for _ in range(i): z = T(z, sgn)
        if z % 2 != b: y += 1 << i
    y += (random.getrandbits(extra_bits) | 1 << extra_bits) << len(bits)
    return y

def check_witness(k, sgn, off):
    pat = [0,1,0,1,0,1,0] + [1] * k + [0, 1]
    bits = [1] + pat                      # an odd input precedes the first zero (as on a list)
    y0 = with_bits(bits, sgn)
    ys = [y0]
    for _ in range(len(bits)): ys.append(T(ys[-1], sgn))
    assert [v % 2 for v in ys[:-1]] == bits
    i = 1                                  # the witness starts at the first zero
    x = ys[i] + sgn * off
    d, dmax, rival_bits = 0, 0, []
    for j in range(i, len(bits)):
        a, b = x % 2, ys[j] % 2
        rival_bits.append(a)
        d += a - b; dmax = max(dmax, d)
        x = T(x, sgn)
        if j + 1 < len(bits):
            assert x != ys[j + 1], 'met early'
            assert d > 0, 'interior deficit must be positive'
    assert x == ys[len(bits)] and d == 0 and dmax == 2
    assert rival_bits == [1,1,1,0,1,0,0] + [1] * k + [0, 0]
    # merger winner height is at most twice the terminal odd input
    assert ys[len(bits)] <= 2 * ys[len(bits) - 1]
    return True

n = 0
for sgn in (1, -1):
    for k in range(1, 41):
        for _ in range(50):
            check_witness(k, sgn, 5); n += 1
print(f'(1) N136 second-row witness: {n} random cases (k=1..40, both signs, y ~ 2^200): all merge at r with max deficit 2')

def gap_word(y, k, sgn):
    """from odd y, the next k gaps (steps to the next odd input) and the end odd input."""
    gaps = []
    for _ in range(k):
        g, z = 1, T(y, sgn)
        while z % 2 == 0: z = T(z, sgn); g += 1
        gaps.append(g); y = z
    return tuple(gaps), y

for sgn in (1, -1):
    k = 7; M = 3 ** k
    seen = {}
    for y in range(9, 400000, 2):
        w, end = gap_word(y, k, sgn)
        r = end % M
        assert seen.setdefault(w, r) == r
    print(f'(2) sign {sgn:+d}: {len(seen)} distinct 7-gap words among odd starts < 400000; each fixes the end mod 3^7')

cnt = 0
for sgn in (1,):
    for _ in range(20000):
        y = random.getrandbits(120) | 1
        seq = [y]
        for _ in range(60):
            g, z = 1, T(seq[-1], sgn)
            while z % 2 == 0: z = T(z, sgn); g += 1
            seq.append(z)
        # use only windows where all gaps are 1 or 2, as on a list
        for e in range(1, 61):
            o, ok = 0, True
            for j in range(1, e + 1):
                a_, b_ = seq[e - j], seq[e - j + 1]
                g = round(math.log2((3 * a_ + 1) / b_))
                if g not in (1, 2): ok = False; break
                o += (g == 1)
                assert math.log2(a_) <= math.log2(seq[e]) + p * j - o + 1e-9
                cnt += 1
            if not ok: continue
print(f'(3) {cnt} backward bounds y_(-j) <= y * 2^(pj - o_j) checked on 120-bit trajectories')
