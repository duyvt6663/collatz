#!/usr/bin/env python3
"""I11 toy: the Collatz analogue over F2[x], polynomials as int bitmasks (bit i = coeff of x^i).

Condensed map (Snapp-Tracy T_P, the one in the task):
    T(f) = f/x                 if x | f      (bit 0 clear)
    T(f) = ((x+1) f + 1)/x     otherwise
Hicks-Mullen-Yucas-Zavislak map C1 (uncondensed, as quoted in Lagarias' annotated bibliography,
arXiv:math/0608208, item 35): C1(f) = (x+1) f + 1 if f(0) != 0, f/x if f(0) = 0.
Every odd condensed step is two C1 steps, so C1steps = Tsteps + oddsteps.
Their theorem: a degree-n polynomial reaches 1 in at most n^2 + 2n C1 steps.

Run: python3 f2x.py [maxdeg]   (default 20). Writes f2x_results.json next to this file.
"""
import json, sys, os, time
from array import array

def T(f):
    return ((f ^ (f << 1)) ^ 1) >> 1 if f & 1 else f >> 1

def deg(f):
    return f.bit_length() - 1

def pstr(f):
    if f == 0: return "0"
    terms = []
    for i in range(deg(f), -1, -1):
        if f >> i & 1:
            terms.append("1" if i == 0 else ("x" if i == 1 else f"x^{i}"))
    return "+".join(terms)

def v_x(g):
    """x-adic valuation of g != 0 (number of trailing zero bits)."""
    return (g & -g).bit_length() - 1

def main(maxdeg=20):
    N = 1 << (maxdeg + 1)
    steps = array('i', [-1]) * N   # condensed steps to reach 1
    odds = array('i', [-1]) * N    # odd (multiply) steps among them
    steps[1] = 0; odds[1] = 0
    viol_deg = 0       # T raised the degree?
    viol_run = 0       # an odd run longer than v_x(f+1), or not ending in an even polynomial?
    t0 = time.time()
    for f in range(2, N):
        if steps[f] >= 0: continue
        path = []
        g = f
        while steps[g] < 0:
            path.append(g)
            h = T(g)
            if deg(h) > deg(g): viol_deg += 1
            g = h
            if len(path) > 10 * (maxdeg + 2) ** 2:
                raise SystemExit(f"no termination from {f}?")
        s, o = steps[g], odds[g]
        for p in reversed(path):
            s += 1; o += (p & 1)
            steps[p] = s; odds[p] = o
    # lemma check on every odd f != 1: exactly v = v_x(f+1) odd steps, then an even polynomial,
    # and the degree stays equal along the run
    for f in range(3, N, 2):
        v = v_x(f ^ 1)
        g = f
        for _ in range(v):
            if not (g & 1) or deg(T(g)) != deg(g): viol_run += 1; break
            g = T(g)
        if g & 1: viol_run += 1
    per = {}
    for n in range(1, maxdeg + 1):
        lo, hi = 1 << n, 1 << (n + 1)
        best_t = max(steps[lo:hi]); best_c = max(steps[f] + odds[f] for f in range(lo, hi))
        arg_t = [f for f in range(lo, hi) if steps[f] == best_t]
        arg_c = [f for f in range(lo, hi) if steps[f] + odds[f] == best_c]
        per[n] = dict(
            n=n, count=hi - lo,
            max_T_steps=best_t, bound_T=(n * n + 3 * n) // 2,
            max_C1_steps=best_c, hicks_bound=n * n + 2 * n, three_n=3 * n,
            argmax_C1=[dict(int=f, bits=bin(f)[2:], poly=pstr(f)) for f in arg_c[:6]],
            n_argmax_C1=len(arg_c),
            argmax_T=[dict(int=f, bits=bin(f)[2:], poly=pstr(f)) for f in arg_t[:6]],
            n_argmax_T=len(arg_t),
            mean_T_steps=sum(steps[lo:hi]) / (hi - lo),
        )
    out = dict(maxdeg=maxdeg, polys_checked=N - 1, all_reach_1=True,
               degree_increases=viol_deg, odd_run_lemma_violations=viol_run,
               seconds=round(time.time() - t0, 1), per_degree=per)
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, sys.argv[2] if len(sys.argv) > 2 else "f2x_results.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    print(f"maxdeg={maxdeg} polys={N-1} degree_increases={viol_deg} lemma_violations={viol_run} t={out['seconds']}s")
    print(" n  maxT  (n^2+3n)/2  maxC1  n^2+2n  3n  #argmaxC1  argmaxC1(first)")
    for n, r in per.items():
        print(f"{n:2d} {r['max_T_steps']:5d} {r['bound_T']:6d} {r['max_C1_steps']:7d} {r['hicks_bound']:6d} {r['three_n']:4d} {r['n_argmax_C1']:6d}   {r['argmax_C1'][0]['poly']}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20)
