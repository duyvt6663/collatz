"""Validate complete row coverage and compare the N231 table and extrema."""
from fractions import Fraction
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

published = {
    2: (1, 9, 1, 2, 1),
    4: (9, 19, 3, 3, 2),
    10: (82, 44, 2, 10, 2),
    16: (275, 64, 10, 13, 10),
    32: (1978, 113, 9, 21, 5),
    64: (14852, 217, 24, 51, 17),
    128: (114760, 427, 25, 113, 25),
    192: (382668, 629, 66, 124, 17),
    224: (593616, 729, 133, 146, 59),
    256: (885970, 834, 191, 168, 167),
    288: (1261316, 933, 239, 193, 176),
    320: (1730022, 1039, 153, 308, 143),
}

rows = Path(sys.argv[1]).read_text().splitlines()
assert len(rows) == 319
cases = 0
losses, ratios, excesses = [], [], []
for expected, row in enumerate(rows, 2):
    label, *fields, elapsed = row.split()
    a, n, count, loss, l, u, h = map(int, fields)
    assert label == 'row' and a == expected and n == 528*a
    assert count == sum((k+1)*(a-k+1)-2 for k in range(a+1) if 100*k >= 63*a)
    assert 1 <= l < a and 0 <= h <= l and 0 <= u-h <= a-l and 100*u >= 63*a
    if a in published:
        assert published[a] == (count, loss, l, u, h)
    cases += count
    losses.append((loss, a, l, u, h))
    ratios.append((Fraction(loss, n), a, l, u, h))
    excesses.append(loss - (9**a).bit_length())
assert cases == 140110546
assert max(losses) == (1040, 319, 14, 308, 8)
assert max(ratios) == (Fraction(19, 2112), 4, 3, 3, 2)
assert max(excesses) <= 29
print(cases, max(losses), max(ratios), max(excesses))
