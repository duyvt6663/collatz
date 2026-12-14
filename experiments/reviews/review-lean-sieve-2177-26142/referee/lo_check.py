"""Check the integer enclosure lo(r) <= 10^21 exp(-r ln2 / q) for every phase used
by the 84 cells (destination prices and interval widths), with 50-digit Decimal."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 60
import importlib.util, sys, os
spec = importlib.util.spec_from_file_location("tables", os.path.join(os.path.dirname(__file__), "tables.py"))
tb = importlib.util.module_from_spec(spec); spec.loader.exec_module(tb)
LN2 = Dm(2).ln()
worst_hi = Dm(0); worst_lo = Dm(1); n = 0
for row in "AB":
    p, q = tb.ROWS[row]
    for z, w in tb.cells(p, q):
        rs = [w] + [(z + j * p) % q + (w - z) for j in range(1, tb.N + 1)]
        for r in rs:
            exact = Dm(tb.M) * (-(Dm(r) * LN2 / q)).exp()
            l = tb.lo(q, r); n += 1
            ratio = Dm(l) / exact
            assert ratio <= 1, (row, r)
            worst_hi = max(worst_hi, ratio); worst_lo = min(worst_lo, ratio)
print(f"{n} phases checked: lo/exact in [{worst_lo:.15f}, {worst_hi:.15f}] (all <= 1)")
