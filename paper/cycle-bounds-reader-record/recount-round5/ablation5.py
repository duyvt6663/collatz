"""What the entry rules of round 5 contribute: the same scheme, level and targets, counted without them.
Usage: python3 ablation5.py cells.json [workers]"""
import json, sys
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal as Dc, getcontext
from recount5 import Cell, ROWS, S, TIP, TOP, CUT
getcontext().prec = 70
LN2, LN3 = Dc(2).ln(), Dc(3).ln()

def plain(args):
    row, level, z, w, t = args
    c = Cell(row, level * 2 ** 60, z, w, t)
    return c.forward({(h, False): 1 for h in range(CUT)}, c.cap)

def main():
    cells = json.load(open(sys.argv[1])); workers = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    with ProcessPoolExecutor(workers) as ex:
        for row in ("a", "b"):
            num, den, last = ROWS[row]; N = last + 1
            mine = [c for c in cells if c[1] == row]; level = mine[0][2]
            vals = list(ex.map(plain, [(row, level, c[3], c[4], c[5]) for c in mine]))
            refined = sum(c[6] for c in mine); deficit = sum(vals)
            credit = sum((c[4] - c[3]) * c[5] for c in mine)
            need = credit - deficit - 2 * N * TOP - N * TIP
            mean = 1 / (2 * (1 - Dc("1e-9")) * LN2) - Dc(need) / ((N + 1) * S * den)
            req = 3 * level * 2 ** 60 * (num * LN2 - den * LN3) / den
            changed = sum(1 for c, v in zip(mine, vals) if v != c[6])
            print(f"row {row.upper()} at {level} without the entry rules: deficit {deficit:,} (with them {refined:,}; {100*(deficit-refined)/Dc(deficit):.3f}% less with them; {changed} of {len(mine)} cells change)")
            print(f"   mean bound {mean:.9f} required {req:.9f} | certifies: {mean < req} | threshold {level*mean/req:.4f}")

if __name__ == "__main__":
    main()
