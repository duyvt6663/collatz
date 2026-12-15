"""Independent check of N252 section 1 (three half-unit hits force commuting blocks).

Shared-across-counts model: window i (length h) is predicted by q_i * L(y_i), q_i = K^{a_i}/2^h,
and a hit means |y_{h+i} - q_i L(y_i)| <= E.  For each triple of starts i<j<k we decide EXACTLY
(rational arithmetic) whether one real line L hits all three, and compare with whether the parity
blocks U=w[i:j], V=w[j:k] commute.  The theorem says: if y_h > 3(x+1) B^n with n = k+1
(B = 9 for 3x+-1, B = 25 for the 5x+1 analogue), every hit triple commutes.
We record the largest ratio y_h / (3(x+1)B^n) at which a NON-commuting triple is still hit
(a near miss below the threshold), and count hit triples at ratio >= 1.
Usage: python3 three_hit.py K sign
"""
import sys, random, math
from fractions import Fraction as Fr

K = int(sys.argv[1]); SIGN = int(sys.argv[2])
B = K * K if K == 3 else 25          # 9 for K=3; 25 for K=5 (re-derived bound, see report)
HALF = Fr(1, 2)

def orbit(x, L):
    y = [x]; w = []; A = [0]
    for _ in range(L):
        t = y[-1]; b = t & 1
        w.append(b)
        y.append((K * t + SIGN) // 2 if b else t // 2)
        A.append(A[-1] + b)
    return y, w, A

def feasible(pts):
    # pts: list of (u, z, e): need a line l with |z - l(u)| <= e at each point
    pts = sorted(pts)
    (u1, z1, e1), (u2, z2, e2), (u3, z3, e3) = pts
    if u1 == u2 or u2 == u3:
        return None                    # repeated state: skip (counted)
    lam = Fr(u3 - u2, u3 - u1)
    d = z2 - lam * z1 - (1 - lam) * z3
    return abs(d) <= e2 + lam * e1 + (1 - lam) * e3

def det_ym(y, m, i, j, k):
    return (y[j] - y[i]) * (m[k] - m[i]) - (y[k] - y[i]) * (m[j] - m[i])

stats = dict(pairs=0, triples=0, hit_ge1=0, hit_ge1_commute=0, bad_ge1=0, det_nonzero_ge1=0,
             skipped=0, worst_bad_ratio=0.0, worst_bad=None, hit_lt1=0, bad_lt1=0,
             E_tests=0, E_hits=0, E_bad=0)

SLACK = int(sys.argv[3]) if len(sys.argv) > 3 else 2
NCAP = int(sys.argv[4]) if len(sys.argv) > 4 else 99
SRC = ['']
def process(x, Hmax, slack_pow=None):
    slack_pow = SLACK if slack_pow is None else slack_pow
    y, w, A = orbit(x, Hmax + 64)
    m = [Fr(K ** A[i], 2 ** i) for i in range(len(A))]
    for h in range(1, Hmax):
        Y = y[h]
        base = 3 * (x + 1)
        if Y <= base * B ** 3 / B ** slack_pow:
            continue
        # largest n considered: ratio >= B^-slack_pow
        n_top = 0
        while Y >= base * B ** (n_top + 1) / B ** slack_pow:
            n_top += 1
        n_top = min(n_top, len(y) - h - 1, NCAP)
        if n_top < 3:
            continue
        stats['pairs'] += 1
        pts = []
        for i in range(n_top):
            a = A[h + i] - A[i]
            q = Fr(K ** a, 2 ** h)
            pts.append((y[i], y[h + i] / q, HALF / q, q))
        for k in range(2, n_top):
            n = k + 1
            ratio = Y / (base * B ** n)
            # E-version: tolerance E = Y/(6(x+1)9^n) when Y > 6(x+1)9^n (K=3 only)
            Etol = Fr(Y, 6 * (x + 1) * B ** n) if (K == 3 and Y > 6 * (x + 1) * B ** n) else None
            for i in range(k - 1):
                for j in range(i + 1, k):
                    stats['triples'] += 1
                    f = feasible([pts[t][:3] for t in (i, j, k)])
                    if f is None:
                        stats['skipped'] += 1; continue
                    U, V = w[i:j], w[j:k]
                    comm = (U + V == V + U)
                    if ratio > 1:
                        if f:
                            stats['hit_ge1'] += 1
                            stats.setdefault('hit_ge1_by_src', {}).setdefault(SRC[0], 0); stats['hit_ge1_by_src'][SRC[0]] += 1
                            stats['hit_ge1_commute'] += comm
                            if not comm: stats['bad_ge1'] += 1
                            if det_ym(y, m, i, j, k) != 0: stats['det_nonzero_ge1'] += 1
                    else:
                        if f:
                            stats['hit_lt1'] += 1
                            if not comm:
                                stats['bad_lt1'] += 1
                                if ratio > stats['worst_bad_ratio']:
                                    stats['worst_bad_ratio'] = float(ratio)
                                    stats['worst_bad'] = (SRC[0], x, h, i, j, k, ''.join(map(str, w[i:k])))
                                if not comm: stats.setdefault('bad_by_src', {}).setdefault(SRC[0], 0)
                                if not comm: stats['bad_by_src'][SRC[0]] += 1
                    if Etol is not None:
                        stats['E_tests'] += 1
                        fe = feasible([(pts[t][0], pts[t][1], Etol / pts[t][3]) for t in (i, j, k)])
                        if fe:
                            stats['E_hits'] += 1
                            if not comm: stats['E_bad'] += 1

def lift(word):
    # smallest residue mod 2^len realising the parity word, plus 2^len (as in N252's lift)
    x = v = 1 << len(word); mm = 1
    for j, b in enumerate(word):
        if v % 2 != b:
            x += 1 << j; v += mm
        v = (K * v + SIGN * b) // 2 if b else v // 2
        mm *= K ** b
    return x

random.seed(252)
X = int(sys.argv[5]) if len(sys.argv) > 5 else {3: 1 << 15, 5: 1 << 11}[K]
SRC[0]='small'
for x in range(1, X + 1):
    process(x, 160 if K == 3 else 120)
SRC[0]='climber'
for kk in range(2, 48):                       # climbers 2^k - 1
    process((1 << kk) - 1, 220)
SRC[0]='random'
for _ in range(300):                          # random large seeds
    process(random.getrandbits(random.choice([40, 64, 100])) | 1, 260)
# adversarial lifted words: u + filler + u, u built from short powers (many commuting triples)
SRC[0]='lifted'
for _ in range(400):
    n = random.randint(4, 9)
    rho = [random.randint(0, 1) for _ in range(random.randint(1, 3))]
    u = (rho * 9)[:n] if random.random() < 0.6 else [random.randint(0, 1) for _ in range(n)]
    filler = [1] * random.randint(20, 90) if K == 3 else [1] * random.randint(10, 40)
    word = u + filler + u
    process(lift(word), len(word) + 2)
print('K', K, 'sign', SIGN, 'B', B)
for k_, v in stats.items():
    print(k_, v)
