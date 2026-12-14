"""Compare my round-two recount (sieve off, S=1024, tip=246, top=5248, cut=12, row A at
2323) with the 42 Lean certificates in WindowCells.lean."""
import re, sys
TIP, TOP = 246, 5248
cells = {}
for line in open(sys.argv[1]):
    a = line.split(); cells[int(a[1])] = (int(a[2]), int(a[3]), list(map(int, a[4:])))
lean = {int(m[0]): tuple(map(int, m[1:])) for m in re.findall(
    r"theorem cell(\d+) : short config cutoff (\d+) (\d+) (\d+) = (\d+) := by", open(sys.argv[2]).read())}
bad = 0; credit = debit = 0
for k, (z, w, hist) in sorted(cells.items()):
    lz, lw, t, cost = lean[k]
    Tp = t + TIP
    mine = sum((Tp - c) * hist[c] for c in range(min(Tp, TOP)))
    bad += (lz, lw, mine) != (z, w, cost)
    credit += t * (w - z); debit += mine
print("round two: cells", len(cells), "Lean certificates", len(lean), "mismatches", bad)
print("credit", credit, "deficit", debit, "lower", credit - debit - 2*41*TOP - 41*TIP)
