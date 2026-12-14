# Exact checks of the deterministic steps of W128's tail lemma, both signs (sigma=+1: 3n+1, sigma=-1: 3n-1).
# (1) Step 1 counting: for a rival word rho with a+d ones and the actual words alpha with a ones that are legal at
#     rho's endpoint class, the starting integers from one representative Y are distinct integers in an interval of
#     length max_alpha sum_j B_j/(3 P_j(alpha)); hence |S| <= 1 + that length <= 1 + s e^R / 3.  Exhaustive, s <= 11.
# (2) Step 2: on real integer realizations, every rival first meeting the actual path at e with gain d_0 >= 0 obeys the
#     pair rule, A = B - z mod 2, z_e = 0, and the backward bound |z_j| <= sum_l (2^(l-j)/3^(a_{j,l+1}))(3^d_{l+1} A_l + B_l)
#     <= 2(e-j) e^R (1 + 3^max d).
# (3) Support: 4g even steps after a past with odd steps leave an endpoint with an equal-time rival gaining >= g.
from fractions import Fraction as F
import random, math
q = math.log(2)/math.log(3)

def words(s):
    for w in range(2**s):
        yield [(w >> (s-1-j)) & 1 for j in range(s)]   # forward order

def K_of(word, sig):
    K = 0
    for j, b in enumerate(word):
        if b: K = 3*K + sig*2**j
    return K

def check_counting(smax, sig):
    worst = 0.0; pairs = 0
    for s in range(1, smax+1):
        W = list(words(s))
        info = []
        for al in W:
            a = sum(al); K = K_of(al, sig)
            c = (K * pow(2, -s, 3**a)) % 3**a if a else 0
            # correction sum_j B_j/(3 P_j), P_j = 3^(ones before j)/2^j
            corr = F(0); ones = 0
            for j, b in enumerate(al):
                if b: corr += F(2**j, 3*3**ones)
                ones += b
            Rm = max(abs(math.log(3**sum(al[:j]) / 2**j)) for j in range(s+1))
            info.append((al, a, K, c, corr, Rm))
        buckets = {}
        for it in info:
            buckets.setdefault((it[1], it[3]), []).append(it)
        for rho, ar, Kr, cr, _, _ in info:
            for a in range(0, ar+1):
                S = buckets.get((a, cr % 3**a if a else 0), [])
                if not S: continue
                Y = cr + 3**ar
                xs = []
                for al, a2, K, c, corr, Rm in S:
                    num = 2**s*Y - K
                    assert num % 3**a == 0
                    x0 = num // 3**a
                    assert x0 > 0
                    # x0 = Y/P_s - sig*corr
                    assert F(x0) == F(Y*2**s, 3**a) - sig*corr
                    xs.append(x0)
                assert len(set(xs)) == len(xs)
                span = max(it[4] for it in S)
                assert len(S) <= 1 + span
                R = max(it[5] for it in S)
                assert len(S) <= 1 + s*math.exp(R)/3 + 1e-9
                worst = max(worst, len(S)/(1+float(span))); pairs += 1
    return worst, pairs

def step(x, sig):
    return (3*x + sig)//2 if x & 1 else x//2

def check_offsets(trials, n, sig, rng):
    nriv = 0; worst = 0.0
    for _ in range(trials):
        x0 = rng.getrandbits(160) | 1 << 159
        xs = [x0]
        for _ in range(n): xs.append(step(xs[-1], sig))
        B = [x & 1 for x in xs[:-1]]
        for e in range(1, n+1):
            a = sum(B[:e])
            # rivals: inverse words of length e from xs[e], first inverse step opposite to actual bit e-1
            stack = [(xs[e], 0, [])]
            while stack:
                v, k, rw = stack.pop()
                if k == e:
                    y0 = v; A = rw[::-1]
                    if sum(A) < a: continue
                    ys = [y0]
                    for _ in range(e): ys.append(step(ys[-1], sig))
                    assert ys[e] == xs[e] and ys[e-1] != xs[e-1]
                    assert [y & 1 for y in ys[:-1]] == A
                    d = [sum(A[j:]) - sum(B[j:e]) for j in range(e+1)]
                    z = [F(xs[j]) - F(3)**d[j] * ys[j] for j in range(e+1)]
                    assert z[e] == 0
                    for j in range(e):
                        assert 2*z[j+1] == 3**B[j]*z[j] + sig*(B[j] - F(3)**d[j+1]*A[j])
                        zn, zd = z[j].numerator, z[j].denominator
                        assert (A[j] - B[j] + zn*zd) % 2 == 0          # A = B - z mod 2 (odd denominator)
                    Rm = max(abs(math.log(3**sum(B[j:l]) / 2**(l-j))) for j in range(e) for l in range(j, e+1))
                    dmax = max(d)
                    for j in range(e):
                        bound = sum(F(2**(l-j), 3**sum(B[j:l+1])) * (F(3)**d[l+1]*A[l] + B[l]) for l in range(j, e))
                        assert abs(z[j]) <= bound
                        assert float(bound) <= 2*(e-j)*math.exp(Rm)*(1 + 3**max(dmax, 0)) + 1e-9
                        worst = max(worst, float(abs(z[j]) / bound) if bound else 0)
                    nriv += 1
                    continue
                cand = []
                if not (k == 0 and B[e-1] == 0):        # even inverse allowed unless actual last bit is even
                    cand.append((2*v, k+1, rw + [0]))
                if (2*v - sig) % 3 == 0 and not (k == 0 and B[e-1] == 1):
                    cand.append(((2*v - sig)//3, k+1, rw + [1]))
                stack.extend(cand)
    return nriv, worst

def best_inverse(Y, t, sig):
    stack = [(Y, 0, 0)]; best = -1
    while stack:
        v, k, o = stack.pop()
        if k == t: best = max(best, o); continue
        stack.append((2*v, k+1, o))
        if (2*v - sig) % 3 == 0: stack.append(((2*v - sig)//3, k+1, o+1))
    return best

def realize(word, sig):
    x = 0; y = 0; c = 1
    for j, b in enumerate(word):
        if (y & 1) != b: y += c; x += 1 << j
        if b: y = (3*y + sig)//2; c *= 3
        else: y //= 2
    return x

def check_support(rng, sig):
    out = []
    for g in range(1, 6):
        mn = 10**9
        for _ in range(300):
            past = [1 if rng.random() < q else 0 for _ in range(40)]; past[-1] = 1
            word = past + [0]*(4*g)
            x = realize(word, sig) + (1 << len(word)) * rng.getrandbits(32)
            for _ in range(len(word)): x = step(x, sig)
            mn = min(mn, best_inverse(x, 4*g, sig))
        assert mn >= g
        out.append((g, mn))
    return out

rng = random.Random(7)
for sig in (1, -1):
    w, p = check_counting(11, sig)
    print(f"sign={'+' if sig>0 else '-'} (1) counting: {p} (rival word, d) buckets, all distinct/integer/inside interval; max |S|/(1+span) = {w:.3f}")
    nr, wz = check_offsets(60, 18, sig, rng)
    print(f"sign={'+' if sig>0 else '-'} (2) offsets: {nr} nonnegative-gain first-meeting rivals (e <= 18) checked; max |z_j|/bound = {wz:.3f}")
    print(f"sign={'+' if sig>0 else '-'} (3) support: (g, min best gain over 300 pasts after 4g evens) = {check_support(rng, sig)}")
