# N158 "two windows" covering claim (reviewer's own code): if no run of non-low dates is longer than k,
# then every window [s, s+k) lies in [a, a+k) U [b, b+k) up to one date, where a = last low date <= s and
# b = first low date > s. Exhaustive over all 0/1 low-indicator strings of length n for small k.
import itertools
worst = 0; checked = 0
for k in range(1, 7):
    n = 3*k + 4
    for bits in itertools.product([0, 1], repeat=n):
        # reject strings with a non-low run longer than k, or with no low date at position 0
        if bits[0] != 1: continue
        run = 0; okrun = True
        for x in bits:
            run = 0 if x else run + 1
            if run > k: okrun = False; break
        if not okrun: continue
        lows = [i for i, x in enumerate(bits) if x]
        for s in range(0, n - 2*k - 1):
            a = max(i for i in lows if i <= s)
            later = [i for i in lows if i > s]
            if not later: continue
            b = later[0]
            uncovered = [t for t in range(s, s+k) if not (a <= t < a+k or b <= t < b+k)]
            worst = max(worst, len(uncovered)); checked += 1
print("windows checked: %d, max uncovered dates: %d (claim <= 1)" % (checked, worst))
