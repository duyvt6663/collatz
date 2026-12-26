"""Totals and thresholds of the round-5 schemes from my own cell values (recount5.py), at the theorems' levels
and one unit below. Usage: python3 totals5.py cells.json [workers]"""
import json, sys
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal as Dc, getcontext, ROUND_CEILING, ROUND_FLOOR
from recount5 import Cell, ROWS, S, TIP, TOP
getcontext().prec = 70
LN2, LN3 = Dc(2).ln(), Dc(3).ln()
PAPER = {"a": dict(level=2151, credit=507025852804382, deficit=36696085359324, need=470329766749821, mean="0.568986378", req="0.568989660", thr="2150.9876", tol="0.028"),
         "b": dict(level=25505, credit=984308291164809, deficit=69488559335384, need=914819731083317, mean="0.576426440", req="0.576431870", thr="25504.7597", tol="0.049")}

def value(args):
    row, level, z, w, t = args
    return Cell(row, level * 2 ** 60, z, w, t).short_refined()[0]

def totals(row, level, cells, ex):
    num, den, last = ROWS[row]; N = last + 1
    mine = [c for c in cells if c[1] == row]
    vals = list(ex.map(value, [(row, level, c[3], c[4], c[5]) for c in mine]))
    credit = sum((c[4] - c[3]) * c[5] for c in mine)
    deficit = sum(vals)
    need = credit - deficit - 2 * N * TOP - N * TIP
    delta = num * LN2 - den * LN3
    mean = 1 / (2 * (1 - Dc("1e-9")) * LN2) - Dc(need) / ((N + 1) * S * den)
    req = 3 * level * 2 ** 60 * delta / den
    return dict(level=level, credit=credit, deficit=deficit, need=need, mean=mean, req=req, thr=level * mean / req,
                tol=(req - mean) * (N + 1) * S * den / deficit * 100, vals=vals)

def main():
    cells = json.load(open(sys.argv[1])); workers = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    with ProcessPoolExecutor(workers) as ex:
        for row in ("a", "b"):
            p = PAPER[row]
            r = totals(row, p["level"], cells, ex)
            same = (r["credit"], r["deficit"], r["need"]) == (p["credit"], p["deficit"], p["need"])
            print(f"row {row.upper()} at {r['level']}: credit {r['credit']:,} deficit {r['deficit']:,} need {r['need']:,} | equal to the paper's Table 3: {same}")
            print(f"   mean bound {r['mean'].quantize(Dc('1e-9'), rounding=ROUND_CEILING)} (paper {p['mean']}) required {r['req'].quantize(Dc('1e-9'), rounding=ROUND_FLOOR)} (paper {p['req']}) | certifies: {r['mean'] < r['req']}")
            print(f"   threshold {r['thr']:.4f} (paper {p['thr']}) | deficit growth tolerated {r['tol']:.3f}% (paper {p['tol']}%)")
            lower = totals(row, p["level"] - 1, cells, ex)
            print(f"   same scheme and targets one unit lower, at {lower['level']}: deficit {lower['deficit']:,} | mean bound {lower['mean']:.9f} required {lower['req']:.9f} | certifies: {lower['mean'] < lower['req']} | threshold {lower['thr']:.6f}")

if __name__ == "__main__":
    main()
