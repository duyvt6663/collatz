"""Compare the referee's tables (ref_tables.py) with the author's prepare() input, field by field."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'author/friends/cycle-gap'))
import certificate as c
from ref_tables import build
for row, idx in (('A', 0), ('B', 1)):
    r, C, rate = c.CASES[row]
    auth = list(map(int, c.prepare(c.w.ROWS[r], c.N, C, rate, 175, 170).split()))
    mine = build(row).split('\n')
    hdr = list(map(int, mine[0].split()))
    assert auth[:6] == hdr[:6], (auth[:6], hdr[:6])
    pos = 6; line = 1; dlo = []; dhi = []
    n = hdr[0]
    for cell in range(hdr[6]):
        F_, alo, ahi, width = auth[pos:pos + 4]; pos += 4
        z, w, lo, hi = map(int, mine[line].split()); line += 1
        f = list(map(int, mine[line].split())); line += 1
        assert F_ == f[n] and width == w - z
        dlo.append(alo - lo); dhi.append(ahi - hi)
        for j in range(n + 1):
            a0 = auth[pos]; costs = auth[pos + 1:pos + 17]; pos += 17
            mc = list(map(int, mine[line].split())); line += 1
            assert a0 == f[j] and costs == mc, (cell, j)
        line += n  # term lines (author computes terms inside count.cpp)
    print(row, 'f and 16 prices identical in all', hdr[6], 'cells;',
          'author lo - referee lo in', sorted(set(dlo)), '; author hi - referee hi in', sorted(set(dhi)))
