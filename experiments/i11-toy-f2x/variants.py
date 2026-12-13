#!/usr/bin/env python3
"""I11 dials: carry-aware variants between the F2[x] toy (no carries) and Collatz (all carries).

Odd step of every variant is "3n+1 then halve" computed with a different amount of carrying.
  trunc_c   : additions n + 2n and (.)+1 done with only c rounds of carry propagation
              (round: s, k = a^b, (a&b)<<1); leftover carries are DROPPED. c=0 is exactly the F2[x]
              map, c=inf is exactly Collatz. c rounds = every carry may travel at most c places.
  mult_only : (3n-1)/2  -- the n+2n carries are real, the constant is carry-free (XOR 1)
  const_only: ((n XOR 2n) + 1)/2 -- multiplication carry-free, the +1 carries
  cap_top   : (3n+1)/2 but the carry out of the top bit is dropped: result mod 2^bitlength(n).
              Size can never grow (the toy's degree property forced), but carries inside stay.
Each start 1 <= n < 2^B is iterated until it hits 1 (or 0), enters a cycle, or exceeds the caps
(steps > STEP_CAP or bitlength > B + GROW_CAP -> 'unresolved'). Memoised over all starts.

Run: python3 variants.py [B]  (default 20). Writes variants_results.json.
"""
import json, sys, os, time
from collections import Counter

STEP_CAP = 100_000
GROW_CAP = 400

def add_c(a, b, c):
    """a + b where carries may travel at most c places: round 0 is XOR (carries generated),
    then c propagation rounds; carries still pending after that are dropped. c=None: exact."""
    if c is None: return a + b
    a, b = a ^ b, (a & b) << 1
    for _ in range(c):
        if b == 0: return a
        a, b = a ^ b, (a & b) << 1
    return a

def make_trunc(c):
    def T(n):
        if not n & 1: return n >> 1
        return add_c(add_c(n, n << 1, c), 1, c) >> 1
    return T

def T_mult_only(n): return (3 * n - 1) >> 1 if n & 1 else n >> 1
def T_const_only(n): return ((n ^ (n << 1)) + 1) >> 1 if n & 1 else n >> 1
def T_cap_top(n):
    if not n & 1: return n >> 1
    return (((3 * n + 1) >> 1) & ((1 << n.bit_length()) - 1))

def classify(T, B):
    status = {1: "->1", 0: "->0"}
    cycles = {}          # min element -> length
    counts = Counter()
    maxbits = 0
    for s in range(1, 1 << B):
        if s in status:
            counts[status[s]] += 1; continue
        path = []; pos = {}
        n = s; verdict = None
        while True:
            if n in status: verdict = status[n]; break
            if n in pos:
                cyc = path[pos[n]:]
                key = min(cyc)
                cycles[key] = len(cyc)
                verdict = "->1" if key == 1 else ("->0" if key == 0 else f"cycle@{key}")
                break
            if len(path) > STEP_CAP or n.bit_length() > B + GROW_CAP:
                verdict = "unresolved"; break
            pos[n] = len(path); path.append(n)
            maxbits = max(maxbits, n.bit_length())
            n = T(n)
        for p in path: status[p] = verdict
        counts[verdict] += 1
    # sanity orbit of 1
    nontriv = {str(k): v for k, v in cycles.items() if k not in (0, 1)}
    return dict(counts=dict(counts.most_common(12)), n_distinct_attractors=len(counts),
                nontrivial_cycles_min_elem_to_length=dict(list(nontriv.items())[:20]),
                n_nontrivial_cycles=len(nontriv), max_bitlength_seen=maxbits,
                T_of_1=T(1))

def main(B=20):
    t0 = time.time()
    out = {"B": B, "variants": {}}
    plan = [(f"trunc_c={c}", make_trunc(c)) for c in (0, 1, 2, 3, 4, 5, 6, 8, 12, 16)]
    plan += [("trunc_c=inf (Collatz)", make_trunc(None)), ("mult_only (3n-1)/2", T_mult_only),
             ("const_only ((n^2n)+1)/2", T_const_only), ("cap_top", T_cap_top)]
    for name, T in plan:
        t1 = time.time()
        r = classify(T, B); r["seconds"] = round(time.time() - t1, 1)
        out["variants"][name] = r
        print(name, json.dumps(r), flush=True)
    # sanity: trunc_c=0 equals the F2[x] map, trunc_c=None equals Collatz
    TF = lambda n: ((n ^ (n << 1)) ^ 1) >> 1 if n & 1 else n >> 1
    TC = lambda n: (3 * n + 1) >> 1 if n & 1 else n >> 1
    out["sanity_c0_is_F2"] = all(make_trunc(0)(n) == TF(n) for n in range(1, 1 << 16))
    out["sanity_cinf_is_Collatz"] = all(make_trunc(None)(n) == TC(n) for n in range(1, 1 << 16))
    out["sanity_c>=bitlength+2_is_Collatz_below_2^16"] = all(make_trunc(17)(n) == TC(n) for n in range(1, 1 << 16))
    out["seconds"] = round(time.time() - t0, 1)
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "variants_results.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    print("sanity", out["sanity_c0_is_F2"], out["sanity_cinf_is_Collatz"], out["sanity_c>=bitlength+2_is_Collatz_below_2^16"])

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20)
