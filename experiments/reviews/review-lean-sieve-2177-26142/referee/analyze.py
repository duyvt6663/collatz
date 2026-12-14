"""Referee analysis: deficits from my own histograms, comparison with the 84 Lean
certificates, the final inequality with independent 60-digit logarithms, and margins.
Usage: python3 -B analyze.py ROW LEVEL HISTFILE [LEANCELLS] [CYCLESSIEVE]
"""
import sys, re
from decimal import Decimal as Dm, getcontext
getcontext().prec = 80
ROWS = {"A": (114208327604, 72057431991), "B": (217976794617, 137528045312)}
FAREY = {"A": (103768467013, 65470613321), "B": (1193652440098, 753110839881)}
S, TIP, TOP, N = 256, 64, 1792, 41


def atanh_inv(k):  # atanh(1/k)
    x = Dm(1) / k; t = x; s = Dm(0); n = 1
    while True:
        term = t / n
        if abs(term) < Dm(10) ** -75: break
        s += term; t *= x * x; n += 2
    return s

LN2 = 2 * atanh_inv(3)
LN3 = LN2 + 2 * atanh_inv(5)


def main():
    row, level, histfile = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    lean = sys.argv[4] if len(sys.argv) > 4 else None
    p, q = ROWS[row]
    B = level * 2**60
    cells = []
    for line in open(histfile):
        a = line.split()
        k, z, w = int(a[1]), int(a[2]), int(a[3])
        hist = list(map(int, a[4:]))
        assert len(hist) == TOP
        cells.append((k, z, w, hist))
    cells.sort()
    assert sum(w - z for _, z, w, _ in cells) == q and cells[0][1] == 0
    leancells = {}
    if lean:
        pat = re.compile(r"theorem cell%s(\d+) : short \(filtered \.%s\) level%s (\d+) (\d+) (\d+) = (\d+) := by" % (row, row.lower(), row))
        for m in pat.finditer(open(lean).read()):
            leancells[int(m.group(1))] = tuple(map(int, m.groups()[1:]))
        assert len(leancells) == 42, len(leancells)

    def deficit(hist, Tp):
        return sum((Tp - c) * hist[c] for c in range(min(Tp, TOP)))

    credit = debit = 0; mism = 0; score_lean = 0; best_total = 0; tdiff = 0
    rows_out = []
    for k, z, w, hist in cells:
        # my own optimal target by full scan of shifted targets tip..top
        best = max(range(TIP, TOP + 1), key=lambda Tp: ((w - z) * Tp - deficit(hist, Tp), -Tp))
        tb = best - TIP
        if lean:
            lz, lw, lt, lcost = leancells[k]
            mine = deficit(hist, lt + TIP)
            ok = (lz, lw) == (z, w) and mine == lcost
            mism += (not ok)
            tdiff += (lt != tb) and ((w - z) * (lt + TIP) - mine) != ((w - z) * best - deficit(hist, best))
            t, cost = lt, mine
        else:
            t, cost = tb, deficit(hist, best)
        rows_out.append((k, z, w, t, cost))
        credit += t * (w - z); debit += cost
        best_total += (w - z) * best - deficit(hist, best)
    need = credit - debit - 2 * N * TOP - N * TIP
    score = credit + q * TIP - debit
    W = Dm(999999999) / Dm(10**9); c8 = Dm(69314718) / Dm(10**8)
    delta = p * LN2 - q * LN3
    d = LN2 / q
    gapL = Dm(41 * S * q) / 2
    gapR = W * (41 * S * 3 * B * delta + need) * c8
    upper = 1 / (2 * c8 * W) - Dm(need) / (41 * S * q)
    required = 3 * B * delta / q
    slack_need = need - (gapL / (W * c8) - 41 * S * 3 * B * delta)   # extra deficit tolerated
    coeff = (gapL / (W * c8) - need) / (41 * S * 3 * delta) / 2**60
    spacing_floor = Dm(q) * q / (3 * LN2) / 2**60
    a, b = FAREY[row]
    farey = (3 * B * ((p * (b + q) + 1) * LN2 - q * (b + q) * LN3)) / (q * (b + q))
    print(f"row {row} level {level}: cells {len(cells)}, lean mismatches {mism if lean else 'n/a'}, "
          f"cells where Lean's target is not score-optimal {tdiff if lean else 'n/a'}")
    print(f"  credit {credit} deficit {debit} need {need} score(Cover total) {score}")
    print(f"  best possible total score with optimal targets {best_total} (Lean-target score {score})")
    print(f"  test need+2*41*top+(Q+41)*tip <= score: {need + 2*41*TOP + (q+41)*TIP <= score}")
    print(f"  spacing Q < 3 B d: {q < 3*B*d}   (needs level > {spacing_floor:.4f} units)")
    print(f"  gap: lhs {gapL:.6f} rhs {gapR:.6f} holds {gapL < gapR}")
    print(f"  mean upper x1e9 {upper*10**9:.3f}  required x1e9 {required*10**9:.3f}")
    print(f"  extra deficit tolerated {slack_need:.1f} = {100*slack_need/debit:.4f}% of the deficit, "
          f"{100*slack_need/need:.5f}% of need")
    print(f"  level coefficient at this need {coeff:.6f} units")
    print(f"  Farey upper-side gap ratio (must exceed 1) {farey:.6f}")
    return rows_out, score


if __name__ == "__main__":
    rows_out, score = main()
    if len(sys.argv) > 5:
        # recompute the Cover chain of CyclesSieve.lean from the right
        row = sys.argv[1]
        txt = open(sys.argv[5]).read()
        pat = re.compile(r"lemma cover%s(\d+) : Cover \(filtered \.%s\) level%s (\d+) (\d+) :=" % (row, row.lower(), row))
        chain = {int(m.group(1)): (int(m.group(2)), int(m.group(3))) for m in pat.finditer(txt)}
        rest = 0; bad = 0
        for k, z, w, t, cost in sorted(rows_out, reverse=True):
            rest = (w - z) * (t + TIP) - cost + rest
            bad += chain[k] != (z, rest)
        print(f"  Cover chain: {len(chain)} lemmas, mismatches {bad}, cover0 {chain[0][1]} (mine {rest})")
