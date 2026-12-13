#!/usr/bin/env python3
"""I11 bridge: F2[x] orbit of f vs integer orbit of N = f(2) (same bits), x <-> 2, x+1 <-> 3.

Integer lifts of the odd step ((x+1) f + 1)/x (in F2, +1 = -1, so there are two lifts):
    L+ : (3n+1)/2   -- the Collatz map
    L- : (3n-1)/2   -- the 3x-1 map (= Collatz on negative integers)
F2 odd step in bits: (n XOR 2n XOR 1) >> 1. The integer step differs from it exactly when the
additions n + 2n (+/-) 1 produce a carry (or borrow).

Run: python3 bridge.py [B]  (default 20: all starts 2 <= N < 2^B). Writes bridge_results.json.
"""
import json, sys, os, time
from collections import Counter

def TF(n): return ((n ^ (n << 1)) ^ 1) >> 1 if n & 1 else n >> 1
def Tp(n): return (3 * n + 1) >> 1 if n & 1 else n >> 1
def Tm(n): return (3 * n - 1) >> 1 if n & 1 else n >> 1
def pc(n): return bin(n).count("1")
def carries_add(a, b):
    """number of carry operations when adding a + b in binary (popcount identity)."""
    return pc(a) + pc(b) - pc(a + b)

def lockstep(N, Tz, cap=10_000):
    """first step k at which F2 and integer orbits from N differ; also whether F2 reached 1 first.
    returns (k or None, cause, f2_steps_to_1)"""
    a = b = N; k = 0
    while True:
        if a == 1 and b == 1:  # both at 1 (F2 fixed point 1; Collatz trivial cycle 1->2->1)
            return None, None, k
        na, nb = TF(a), Tz(b)
        k += 1
        if na != nb:
            cause = "mult" if (a & (a << 1)) else "const"   # adjacent 1-bits -> n+2n carries
            return k, cause, None
        a, b = na, nb
        if k > cap: return None, "cap", None

def main(B=20):
    t0 = time.time()
    res = {}
    # A. lockstep divergence
    for name, Tz in (("Lplus_3n+1", Tp), ("Lminus_3n-1", Tm)):
        firstk = Counter(); cause = Counter(); same_to_1 = 0; first_odd = Counter()
        for N in range(2, 1 << B):
            k, c, s = lockstep(N, Tz)
            if k is None: same_to_1 += 1
            else: firstk[k] += 1; cause[c] += 1
            # index of first odd step of the shared prefix (for L+: divergence happens exactly there)
        tot = (1 << B) - 2
        mean_k = sum(k * v for k, v in firstk.items()) / max(1, sum(firstk.values()))
        res[name] = dict(starts=tot, identical_until_1=same_to_1,
                         frac_identical_until_1=same_to_1 / tot,
                         diverged=sum(firstk.values()), cause=dict(cause),
                         mean_first_divergence_step=mean_k,
                         first_divergence_hist={str(k): firstk[k] for k in sorted(firstk)[:25]},
                         max_first_divergence_step=max(firstk) if firstk else None)
    # check: under L+ the first divergence is always the first odd step
    ok = 0
    for N in range(2, 1 << 16):
        k, c, _ = lockstep(N, Tp)
        j = (N & -N).bit_length()  # first odd value is reached after v2(N) halvings; its step is v2(N)+1
        ok += (k == j) or (N & (N - 1) == 0 and k is None)   # powers of 2 never diverge
    res["Lplus_divergence_is_first_odd_step_N<2^16"] = ok == (1 << 16) - 2
    # A2. 2-adic sameness: in BOTH settings, N mod 2^k <-> first k parity bits is a bijection
    def parvec(N, Tz, k):
        v = 0
        for i in range(k):
            v |= (N & 1) << i; N = Tz(N)
        return v
    bij = {}
    for name, Tz in (("F2", TF), ("Z_3n+1", Tp), ("Z_3n-1", Tm)):
        bij[name] = all(len({parvec(N, Tz, k) for N in range(1 << k)}) == 1 << k for k in range(1, 15))
    res["parity_vector_bijection_k<=14"] = bij
    # how often do F2 and Z (3n+1) give the SAME first-k parity vector for the same N?
    agree = {}
    for k in (4, 8, 12):
        agree[str(k)] = sum(parvec(N, TF, k) == parvec(N, Tp, k) for N in range(1 << k)) / (1 << k)
    res["frac_same_parity_vector_F2_vs_3n+1"] = agree
    # B. one-step carry ledger on actual Collatz orbits (L+), all odd values visited from N < 2^B
    seen = set(); odd_steps = up = 0; carry_tot = 0; carry_mult = 0; even_steps = 0
    pot = {k: [0, 0] for k in ("bitlength", "popcount", "adjacent_pairs", "bitlength+popcount", "zeros")}
    def P(n):
        return {"bitlength": n.bit_length(), "popcount": pc(n), "adjacent_pairs": pc(n & (n >> 1)),
                "bitlength+popcount": n.bit_length() + pc(n), "zeros": n.bit_length() - pc(n)}
    run_ratio = []  # for whole orbits: (#top carries U, #even steps E)
    for N in range(2, 1 << B):
        n = N; U = E = 0
        while n != 1:
            if n in seen and n < N:   # orbit tail already counted (all n < N already processed)
                break
            nxt = Tp(n)
            if n not in seen:
                seen.add(n)
                pn, pq = P(n), P(nxt)
                for k in pot:
                    pot[k][0] += 1; pot[k][1] += pq[k] > pn[k]
                if n & 1:
                    odd_steps += 1
                    up += nxt.bit_length() > n.bit_length()
                    cm = carries_add(n, 2 * n); carry_mult += cm
                    carry_tot += cm + carries_add(3 * n, 1)
                else:
                    even_steps += 1
            n = nxt
    res["carry_ledger_Lplus"] = dict(
        distinct_values=len(seen), odd_steps=odd_steps, even_steps=even_steps,
        frac_odd_steps_bitlength_up=up / odd_steps, log2_3_over_2=0.5849625007211562,
        mean_carries_per_odd_step=carry_tot / odd_steps,
        mean_mult_carries_per_odd_step=carry_mult / odd_steps,
        potential_increase_fraction={k: v[1] / v[0] for k, v in pot.items()})
    # C. odd-run lemma over Z: from odd n, exactly v2(n+1) odd steps then even; n=2^k m-1 -> 3^k m-1
    viol = 0; growth = Counter()
    for n in range(3, 1 << 18, 2):
        k = ((n + 1) & -(n + 1)).bit_length() - 1
        m = (n + 1) >> k
        g = n
        for _ in range(k):
            if not g & 1: viol += 1; break
            g = Tp(g)
        if g & 1 or g != 3 ** k * m - 1: viol += 1
        growth[g.bit_length() - n.bit_length()] += 1
    res["Z_odd_run_lemma_violations_n<2^18"] = viol
    res["Z_odd_run_bitlength_change_hist"] = {str(k): v for k, v in sorted(growth.items())}
    res["seconds"] = round(time.time() - t0, 1); res["B"] = B
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "bridge_results.json"), "w") as fh:
        json.dump(res, fh, indent=1)
    print(json.dumps(res, indent=1))

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20)
