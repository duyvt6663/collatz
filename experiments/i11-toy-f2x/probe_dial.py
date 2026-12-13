#!/usr/bin/env python3
"""I11 dial probe at large sizes: carry-truncation dial trunc_c (see variants.py) on random starts.

For each c and each size 2^b, R random odd starts (seed fixed) are iterated until they hit 1 or 0,
enter a cycle (exact detection by a visited dict) or pass STEP_CAP steps.
Also measures, along EXACT Collatz orbits from the same starts, the fraction of odd steps whose
3n+1 needs more than c carry-propagation rounds (= where trunc_c and Collatz disagree).

Run: python3 probe_dial.py   Writes probe_dial_results.json.
"""
import json, os, random, time
from collections import Counter
from variants import make_trunc

STEP_CAP = 20_000

def run(T, s):
    seen = {}; n = s; k = 0
    while True:
        if n == 1: return "->1"
        if n == 0: return "->0"
        if n in seen:
            cyc_len = k - seen[n]
            m = n; mn = n
            for _ in range(cyc_len):
                m = T(m); mn = min(mn, m)
            return f"cycle(min={mn},len={cyc_len})"
        if k > STEP_CAP: return "unresolved"
        seen[n] = k; n = T(n); k += 1

def main():
    t0 = time.time()
    rng = random.Random(20261213)
    R = 2000
    import sys
    cs = [int(a) if a != "inf" else None for a in sys.argv[1].split(",")] if len(sys.argv) > 1 else [2, 4, 6, 8, 10, 12, 16, 20, 24, None]
    sizes = [40, 64]
    starts = {b: [rng.getrandbits(b) | (1 << (b - 1)) | 1 for _ in range(R)] for b in sizes}
    TC = make_trunc(None)
    out = {"R": R, "STEP_CAP": STEP_CAP, "sizes_bits": sizes, "by_c": {}}
    for c in cs:
        T = make_trunc(c); key = "inf" if c is None else str(c)
        out["by_c"][key] = {}
        for b in sizes:
            verdicts = Counter(); cycles = Counter()
            for s in starts[b]:
                v = run(T, s)
                if v.startswith("cycle"): cycles[v] += 1; verdicts["cycle"] += 1
                else: verdicts[v] += 1
            # disagreement rate along exact Collatz orbits
            odd = dis = 0
            if c is not None:
                for s in starts[b][:300]:
                    n = s
                    while n != 1:
                        if n & 1:
                            odd += 1; dis += T(n) != TC(n)
                        n = TC(n)
            out["by_c"][key][str(b)] = dict(verdicts=dict(verdicts), top_cycles=dict(cycles.most_common(5)),
                                           n_distinct_cycles=len(cycles),
                                           frac_odd_steps_trunc_differs=(dis / odd) if odd else 0.0)
            print(key, b, dict(verdicts), dict(cycles.most_common(3)), round(dis / odd, 5) if odd else 0, flush=True)
    out["seconds"] = round(time.time() - t0, 1)
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, sys.argv[2] if len(sys.argv) > 2 else "probe_dial_results.json"), "w") as fh:
        json.dump(out, fh, indent=1)

if __name__ == "__main__":
    main()
