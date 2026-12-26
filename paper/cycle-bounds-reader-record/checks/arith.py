# Arithmetic of paper/cycle-bounds/main.tex (draft of 24 December 2026), recomputed with exact integers and 60-digit logs.
from decimal import Decimal as Dc, getcontext, ROUND_FLOOR, ROUND_CEILING
getcontext().prec = 70
ln2, ln3 = Dc(2).ln(), Dc(3).ln()
U = 2 ** 60
rows = {"A": dict(a=103768467013, b=65470613321, p=114208327604, q=72057431991),
        "B": dict(a=1193652440098, b=753110839881, p=217976794617, q=137528045312)}
ok = True
def chk(name, cond):
    global ok; ok &= bool(cond); print(("ok   " if cond else "FAIL ") + name)
for k, r in rows.items():
    a, b, p, q = r["a"], r["b"], r["p"], r["q"]
    chk(f"row {k}: p*b - a*q = 1", p * b - a * q == 1)
    chk(f"row {k}: a/b < log2(3) < p/q", Dc(a) / b < ln3 / ln2 < Dc(p) / q)
    r["delta"] = p * ln2 - q * ln3; r["d"] = ln2 / q
    chk(f"row {k}: 0 < delta < d", 0 < r["delta"] < r["d"])
    chk(f"row {k}: (a+p-1) log 2 < (b+q) log 3", (a + p - 1) * ln2 < (b + q) * ln3)
    print(f"     a+p = {a+p:,}  b+q = {b+q:,}  sum = {a+p+b+q:,}  delta = {r['delta']:.6E}  d = {r['d']:.6E}")
A, B = rows["A"], rows["B"]
chk("target A: 217,976,794,617 and 137,528,045,312 and 355,504,839,929", (A["a"] + A["p"], A["b"] + A["q"], A["a"] + A["p"] + A["b"] + A["q"]) == (217976794617, 137528045312, 355504839929))
chk("target B: 1,411,629,234,715 and 890,638,885,193 and 2,302,268,119,908", (B["a"] + B["p"], B["b"] + B["q"], B["a"] + B["p"] + B["b"] + B["q"]) == (1411629234715, 890638885193, 2302268119908))
chk("row A: 2p > a+p, so t = 1", 2 * A["p"] > A["a"] + A["p"])
chk("row B: t <= 6", (B["a"] + B["p"] - 1) // B["p"] == 6)
chk("d < 1e-10 in both rows", A["d"] < Dc("1e-10") and B["d"] < Dc("1e-10"))
for lvl in (25505, 25529): chk(f"row B: q/(3D) < d at level {lvl}", Dc(B["q"]) / (3 * lvl * U) < B["d"])
print(f"     structural floor q^2/(3 log 2): A {Dc(A['q'])**2/(3*ln2)/U:.2f}  B {Dc(B['q'])**2/(3*ln2)/U:.2f}   (paper: 2,165.76 and 7,889.26)")
print(f"     plain-bound level for target A: {Dc(A['q'])/(3*A['delta'])/U:.2f}  for B: {Dc(B['q'])/(3*B['delta'])/U:.2f}   (paper: 3,781 and 44,247)")
print(f"     76/2075 = {Dc(76)/2075*100:.2f}%   25505-2075 = {25505-2075}   25529-2075 = {25529-2075}   log2(25505/2075) = {(Dc(25505)/2075).ln()/ln2:.2f}")
# Table 3: level, row, credit, deficit, need, mean bound, required, N, prices per window, S, tau, top
T3 = [("2323", "A", 349082001804993, 25793581026435, 323288420338136, "0.614484475", "0.614487671", 41, 41, 1024, 246, 5248),
      ("2177", "A", 118912522154812, 8708926523262, 110203595481982, "0.575636246", "0.575867266", 41, 41, 256, 64, 1792),
      ("26142", "B", 204060464542913, 15648306332274, 188412158061071, "0.590822483", "0.590828540", 41, 41, 256, 64, 1792),
      ("2159", "A", 282691232190123, 20709956056377, 261981275741130, "0.571061116", "0.571105846", 41, 42, 576, 360, 4608),
      ("25529", "B", 553820927995293, 39107436896571, 514713490677378, "0.576956802", "0.576974286", 44, 45, 576, 360, 4608),
      ("2151", "A", 507025852804382, 36696085359324, 470329766749821, "0.568986378", "0.568989660", 41, 42, 1020, 637, 8160),
      ("25505", "B", 984308291164809, 69488559335384, 914819731083317, "0.576426440", "0.576431870", 44, 45, 1020, 637, 8160)]
w = 1 - Dc("1e-9")
print("level row | need ok | mean bound (mine, paper) | required (mine, paper) | threshold | deficit growth tolerated")
for lvl, row, credit, deficit, need, mb, req, N, prices, Sc, tau, top in T3:
    r = rows[row]; q = r["q"]; D = int(lvl) * U
    need_ok = credit - deficit - 2 * N * top - N * tau == need
    mean = 1 / (2 * w * ln2) - Dc(need) / (prices * Sc * q)
    required = 3 * D * r["delta"] / q
    mean_up = mean.quantize(Dc("1e-9"), rounding=ROUND_CEILING); req_dn = required.quantize(Dc("1e-9"), rounding=ROUND_FLOOR)
    thr = int(lvl) * mean / required
    tol = (required - mean) * prices * Sc * q / deficit * 100
    # The paper computes both columns from rational bounds on the logarithms, so its mean bound may be a few units
    # of the ninth decimal above mine and its required value a few units below; any other difference is an error.
    dm = (Dc(mb) - mean_up) * 10**9; dr = (req_dn - Dc(req)) * 10**9
    good = need_ok and 0 <= dm <= 3 and 0 <= dr <= 3 and Dc(mb) < Dc(req)
    ok &= good
    note = "equal" if dm == 0 and dr == 0 else f"paper is more cautious by {int(dm)} and {int(dr)} units of the ninth decimal"
    print(f"{lvl:>6} {row} | {need_ok} | {mean_up} {mb} | {req_dn} {req} | {thr:.4f} | {tol:.3f}% | {'ok' if good else 'DIFFERS'} ({note})")
for lvl, row, N, Sc, top in (("2323", "A", 41, 1024, 5248), ("2177", "A", 41, 256, 1792), ("2159", "A", 41, 576, 4608), ("25529", "B", 44, 576, 4608), ("2151", "A", 41, 1020, 8160), ("25505", "B", 44, 1020, 8160)):
    chk(f"top <= N*S/4 at {lvl}: {top} <= {N*Sc//4}", top <= N * Sc / 4)
chk("2^(20+2*44+22) = 2^130 < 2^136", 20 + 2 * 44 + 22 == 130)
chk("capCeil3 + capFloor3 = m - floor(m/3) for m up to 10^5", all((m + 2) // 3 + (m + 1) // 3 == m - m // 3 for m in range(100001)))
chk("mirror cycles of 3x-1: 2^L < 3^K for (K,L) = (1,1), (2,3), (7,11)", all(2 ** L < 3 ** K for K, L in ((1, 1), (2, 3), (7, 11))))
print(f"     required mean at level 2075: {3*2075*U*A['delta']/A['q']:.6f}; the segment search gives 2075/3781 = {Dc(2075)/3781:.6f}")
print("ALL ARITHMETIC CHECKS PASS" if ok else "SOME CHECK FAILED")
