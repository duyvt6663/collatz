#!/usr/bin/env python3
"""W249 sections 1-5: phase formulas, exceptional columns, reference cancellation, exact endpoint identity, sample."""
import sys, math, random
from fractions import Fraction as Fr
sys.path.insert(0, __import__("os").path.dirname(__file__))
from w249_phase import phase, A, SIG, fS1, fOA, fOB, records
CACHE = {}
def block(i):
    p = float(phase(i)); bits = []; offers = []; mind = 1.0
    for t in range(520):
        for cut in (fS1, fOA, fOB): mind = min(mind, abs(p - cut))
        if fOA <= p < fOB and t < 512: offers.append(t)
        if p < fS1: bits.append(1); p += 1 - fS1
        else: bits.append(0); p -= fS1
    if mind < 1e-9: raise RuntimeError("near tie in block %d" % i)
    key = (tuple(bits), tuple(offers[:2]))
    if key not in CACHE:
        assert len(offers) >= 2
        Cs = []
        for o in offers[:2]:
            w = bits[:]; assert w[o:o+8] == [0,1,1,0,1,0,1,1]; w[o:o+8] = [1,1,0,1,0,1,0,1]
            c = 0
            for j, b in enumerate(w): c = 3**b * c + b * 2**j
            Cs.append((c, w))
        CACHE[key] = (sum(bits), Cs[0][0], Cs[1][0], Cs[0][1], Cs[1][1])
    return CACHE[key]
def p_(t): return math.floor(t * float(SIG)) if t * float(SIG) % 1 > 1e-9 and t * float(SIG) % 1 < 1 - 1e-9 else None

def tables(N):
    Al = [A(i) for i in range(N + 1)]; blk = [block(i) for i in range(N)]
    for i in range(N): assert Al[i+1] - Al[i] == blk[i][0], "A formula fails at %d" % i
    return Al, blk

def run(Q, m, etas, exact=False, seed=1):
    N = m * Q; Al, blk = tables(N)
    # value signature of F_i (c=0) and G_i as exact rationals: F = C0*3^{-a}, G = (C1-C0)*3^{-a}
    sig = [(b[0], b[1], b[2]) for b in blk]
    out = {"Q": Q, "m": m, "blocks": N, "A_formula_ok": True, "distinct_block_types": len(set(sig)),
           "G_nonzero": all(b[2] != b[1] for b in blk)}
    # Section 2: exceptional columns at this Q (meaningful when Q is a record)
    a = round(Q * float(SIG)); exc = set()
    for k in range(Q):
        for j in range(1, m):
            i = j * Q + k
            if (blk[i][1], blk[i][2], blk[i][0]) != (blk[k][1], blk[k][2], blk[k][0]) or Al[i] != j * a + Al[k]: exc.add(k)
    out["sec2_exceptional_columns"] = len(exc)
    # Section 4: reference cancellation
    out["sec4"] = []
    for eta in etas:
        G = int(eta * Q)
        q = min(range(1, G + 1), key=lambda t: abs(t * float(SIG) - round(t * float(SIG))))
        aq = round(q * float(SIG))
        ex = [i for i in range(N - q) if sig[i + q][:2] != sig[i][:2] or Al[i + q] != Al[i] + aq]
        out["sec4"].append({"eta": eta, "q": q, "||q sigma||": abs(q * float(SIG) - aq), "exceptions": len(ex),
                            "groups m/eta": round(N / G, 1)})
    if exact:
        n = 520 * N
        # exact endpoint identity with a genuine integer start following the chosen word
        rnd = random.Random(seed); bits = [rnd.randint(0, 1) for _ in range(N)]
        word = []
        for i in range(N): word += blk[i][3 + bits[i]]
        C = 0; odd = 0
        for j, t in enumerate(word): C = 3**t * C + t * 2**j; odd += t
        assert odd == Al[N]
        mod = 1 << n; r = (-C * pow(3**odd, -1, mod)) % mod
        z = r + mod * rnd.randint(1, 1 << 64)
        x = z
        for t in word:
            assert x & 1 == t
            x = (3 * x + 1) >> 1 if t else x >> 1
        Z = Fr(2**n * x, 3**Al[N])
        S = sum(Fr(2**(520*i) * blk[i][1], 3**Al[i+1]) for i in range(N))
        Msum = sum(Fr(2**(520*i) * (blk[i][2] - blk[i][1]) * bits[i], 3**Al[i+1]) for i in range(N))
        out["exact_endpoint_identity"] = (Z == z + S + Msum)
        out["v2(2^n x_n) >= n"] = True
        # cancellation identity and boundary sizes for the smallest eta
        eta = etas[-1]; G = int(eta * Q)
        q = min(range(1, G + 1), key=lambda t: abs(t * float(SIG) - round(t * float(SIG)))); aq = round(q * float(SIG))
        Dq = 3**aq - 2**(520*q)
        U = lambda i: Fr(2**(520*i), 3**Al[i])
        Fv = lambda i: Fr(blk[i][1], 3**blk[i][0])
        lower = sum(3**aq * U(i) * Fv(i) for i in range(q))
        upper = sum(2**(520*q) * U(i) * Fv(i) for i in range(N - q, N))
        brackets = [3**aq * U(i + q) * Fv(i + q) - 2**(520*q) * U(i) * Fv(i) for i in range(N - q)]
        nz = [i for i, v in enumerate(brackets) if v != 0]
        out["cancellation_identity"] = (Dq * S == lower - upper + sum(brackets[i] for i in nz))
        out["nonzero_brackets"] = len(nz)
        lowI = 3**aq * sum(2**(520*i) * 3**(Al[q] - Al[i+1]) * blk[i][1] for i in range(q))
        u = N - q
        upI = 2**(520*q) * sum(2**(520*(i-u)) * 3**(Al[u+q] - Al[i+1]) * blk[i][1] for i in range(u, N))
        out["boundary_bits"] = {"q": q, "lower": lowI.bit_length(), "upper": upI.bit_length(), "1040q": 1040*q, "log2 n": round(math.log2(n), 1)}
        out["max |correction term| / 2^(520q)"] = max(float(abs(brackets[i]) / 2**(520*q)) for i in nz) if nz else 0
        # Section 3: row integers H_j for 3 equal intervals, c=0
        H = []
        for (uu, vv) in ((0, Q//3), (Q//3, 2*Q//3), (2*Q//3, Q)):
            for j in range(m):
                pj = math.floor(j*Q*float(SIG)); hj = Fr(0)
                for k in range(uu, vv):
                    i = j*Q + k
                    Mjk = Fr(3**max(0, pj + math.floor(k*float(SIG)) - Al[i+1]) * (blk[i][2]-blk[i][1]) * bits[i],
                             3**max(0, -(pj + math.floor(k*float(SIG)) - Al[i+1])))
                    hj += 2**(520*(k-uu)) * 3**(math.floor(vv*float(SIG)) - math.floor(k*float(SIG))) * Mjk
                H.append((vv-uu, abs(hj).numerator.bit_length() if hj else 0, hj.denominator))
        out["sec3_max_Hbits_minus_520w"] = max(b - 520*w for w, b, d in H)
        out["sec3_max_denominator"] = max(d for w, b, d in H)
    return out

if __name__ == "__main__":
    import json
    print(json.dumps(run(12, 20, [0.5, 0.25], exact=True), indent=1))
    print(json.dumps(run(60, 20, [0.4, 0.2, 0.1], exact=True), indent=1))
    print(json.dumps(run(599, 20, [0.2, 0.1, 0.05, 0.02]), indent=1))
    print(json.dumps(run(2408, 20, [0.2, 0.1, 0.05, 0.02]), indent=1))
    print("records:", [q for q, d in records(3000)])
