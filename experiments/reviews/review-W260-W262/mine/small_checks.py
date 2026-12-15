"""Split of W263's 9,990 'forced' gap-two candidates by branch, and the role of y>=21 in W262."""
from common import T, parents, first_from_below
from collections import Counter

c = Counter()
for y in range(21, 20000, 2):
    short_y = first_from_below(y, y, 3) is not None
    for V in (3*y - 3, 3*y + 5):
        quick = short_y or first_from_below(V, y, 3) is not None
        c[('3y-3' if V == 3*y-3 else '3y+5', 'short' if quick else 'forced')] += 1
print('W263 gap-two candidates by branch:', dict(c))

# W262 for small odd y (below the stated 21): does the backward residue argument still go through?
bad = []
for y in range(1, 21, 2):
    V = 3*y + 5
    if first_from_below(y, y, 3) is not None or first_from_below(V, y, 3) is not None:
        continue
    paths = [(V,)]
    for _ in range(5):
        paths = [p+(q,) for p in paths for q in parents(p[-1]) if 3*q < 32*y+46 and not (q % 3 == 0 and q > y)]
        if any(p[-1] < y for p in paths):
            bad.append((y, [p for p in paths if p[-1] < y][:1])); break
print('odd y<21 where the dichotomy fails (backward paths of length<=5):', bad or 'none')
