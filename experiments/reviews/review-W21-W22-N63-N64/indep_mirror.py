"""Sign-blindness test for N64: run the same run-plus-descent certificate at small scales where real cycles exist."""
from indep_runs import enumerate_runs, descent

def certify(low, cap, sign, maxdepth=60):
    try:
        counts, _ = enumerate_runs(low, cap, sign, maxdepth=maxdepth)
    except RuntimeError as e:
        return "no certificate: %s (a run never ends: the whole cycle fits in the octave)" % e
    out = []
    for n in sorted(counts):
        if counts[n] == 0: continue
        _, classes = enumerate_runs(low, cap, sign, want=n)
        tot, worst, stuck = descent(classes, low, sign, guard=500)
        out.append((n, tot, worst, sorted(stuck)[:8]))
    return out

for sign, low, cap in [(-1, 17, 17), (-1, 17, 40), (-1, 5, 5), (1, 1, 1), (1, 17, 17), (1, 5, 40)]:
    print("sign %+d low %d cap %d:" % (sign, low, cap), certify(low, cap, sign))
