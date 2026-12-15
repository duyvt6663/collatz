# Referee report: "Can C07 be raised to 112 local minima?" (m ≥ 112 short certificate, m ≥ 137 long run)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** `experiments/friends/m-cycle-112/` as found on disk on the review date: REPORT.md (28,733 bytes, last modified 15 Dec 14:51 local), calibration.py, certificate.py, audit.py, replay.py, shapes.py, build.sh, two.cpp, three.cpp, four.cpp, witnesses.cpp, direct.cpp, and the data files rises.txt (314 maxima), cycle.txt (6 descent checks), short.txt (17 maxima), lean.txt, computed.txt with their logs. Map context: C06 and C07 (revision 1130), W17 v6, W18 v2, and `Collatz/Statements.lean` (`IsMCycle`, `NoMCyclesUpTo`, `VerifiedBelow`). The request came from collatz-check. I wrote no map items, docs or notes and committed nothing.
**Primary source opened:** Simons and de Weger, *Theoretical and computational bounds for m-cycles of the 3n+1 problem*, Acta Arith. 117 (2005), from the PDF linked in the report (a scan, read through an OCR text layer). I read Theorem 3 (p. 55), Lemma 4 and Corollary 5 (pp. 57–58), Lemma 8 (p. 59), and Lemma 12 and Corollary 13 (p. 61). **Not opened:** Rhin 1987 (a book chapter), Bařina 2025 (I took the 2^71 statement from C06), Hercher 2023 and the Alick and Marshall repositories. The proof does not use them; see §1.
**Evidence:** I rebuilt and reran every script of the author's unchanged (§8.1). I wrote three new search programs and an exact certificate checker from the report's definitions, not from the author's code (§8.2). Everything is in `experiments/reviews/review-m-cycle-137/`.

## 0. Verdict in one paragraph

**m ≥ 112 is proved** from the two published inputs the author names. Those are Bařina's computer check that every number below 2^71 reaches 1, and Rhin's bound as stated in Simons–de Weger's Lemma 12. In project terms: `VerifiedBelow (2^71) → NoMCyclesUpTo 111`, as a computer-assisted result. The project can raise C07 from 91 to 111 on that basis, without Hercher's computer searches and without the project's own 2075-unit data. I re-derived every inequality the argument uses and found no error. My own search program (a different algorithm) gives exactly the same 17 finite maxima. My own exact checker reproduces all six range rows, and so do the author's two programs. **m ≥ 137 is computed but not yet independently replicated.** Its logic and arithmetic are the same as for 112 and check out: from the author's data my checker also gets exactly 137. But that bound uses 37 large searches, and 21 of them were run only by the author's programs. These are six pair maxima up to 5.9 million bits, eleven triple maxima up to 36,078 bits, the four-rise maxima at 320, 527 and 852 bits, and the five-rise descent check at 120 bits. The searches I could afford reproduced exactly, but with them alone the bound is **m ≥ 119**. So 137 should not go into C07 until those 21 numbers have a second implementation. No verification threshold changes (2075, 2727, 3781, …), because this work bounds the number of valleys of a cycle, not its length. The sign test passes. The +1 enters through the rise law (the 2-adic fixed point −1), through the sign of the cycle identity and through Bařina's check. The 3n−1 cycles (minima 1, 5 and 17) lie below 2^71, so the argument cannot be run for the mirror and proves nothing false there. Hercher's printed-width discrepancy is real but irrelevant: the certificate uses Hercher's numbers only as places to split the range.

## 1. Inputs: what is used, and how

| Input | Used where | Status and check |
|---|---|---|
| **Bařina 2025:** every n < 2^71 reaches 1 | Every cycle element is > 2^71 (2^71 itself halves to 1). This gives the 1/n_i ≤ 2^−71 charge, the 2^−71 slack in the height step, and the stopping point of the descent checks. | **Used correctly.** The strict bound is fine because 2^71 is even. Bařina covers all n, and the proof only needs odd minima. Taken as published, via C06; I did not reopen the paper. 2048 units are used throughout, and 2075 only in side comparisons. |
| **Simons–de Weger Lemma 12** (Rhin): Λ > e^{−13.3(0.46057+log K)} | The ceiling K < 10^32 for m ≤ 140 (via Cor. 13) | **Used with its exact constants.** SdW prove it from Rhin's Proposition (p. 160) with H = K+L, plus their Lemma 8: K+L < 1.000001·δK. Lemma 8 needs m/(X₀ log 2) < 10^−17 K, which holds a fortiori at X₀ = 2^71. The constants are consistent: e^{0.46057} = 1.5849772 > 1.000001·δ = 1.5849641. Rhin's proposition itself was not reopened. This is the same reliance C07 already has through Hercher. |
| **SdW Corollary 13:** x_min < m·e^{13.3(0.46057+log K)} | Same ceiling | Exact restatement (their x_min is the report's n_min). |
| Hercher 2023 + corrigendum | Calibration (§1 of REPORT.md); the optional shape list; the six split points q_a | **Not a premise of the certificate.** The split points only cut [1, 10^32) into six ranges, and the lower bound for Λ is recomputed at each cut. Any other cuts would be equally valid. |
| Alick and Marshall code or tables | Ideas; comparison tables lean.txt and computed.txt | **Not used** by certificate.py. The tables appear only in audit.py comparisons. All maxima used were computed by the author's own programs, and the 17 for m ≥ 112 also by mine. |
| Project 2075 units, N13, Lean F1–F6 | none | Not used. |

## 2. REPORT.md §2: the inequalities and the cut argument

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | k_i = v₂(n_i+1) ≤ x_i, and 2(n_{i+1}+1) ≤ (3/2)^{k_i}(n_i+1)+1 | **correct** | Odd steps send n+1 to (3/2)(n+1). The run from n_i = 2^k·a−1 ends at the even peak 3^k·a−1 = 2^ℓ·n_{i+1} with ℓ ≥ 1, so n_{i+1}+1 ≤ (3^k·a+1)/2. This is SdW's chain equation. |
| 2 | x_{i+1} ≤ x_i + g·k_i − 1 + 2^−71 and x_{i+1} ≤ δ·x_i | **correct** | log₂(1+1/(3^k a)) ≤ 1/(1.5(n_i+1) ln 2) < 0.97·2^−71 because n_i > 2^71. Then k_i ≤ x_i gives δx_i − 1 + 2^−71 < δx_i. |
| 3 | 0 < Λ = Σ log(1+1/(3n)) < Σ (1−(2/3)^{k_i})/n_i < m/X | **correct** | The product of T(n)/n around the cycle is 2^{−P}·3^K·∏(1+1/(3n)) = 1. Within a run, the j-th odd input is ≥ (3/2)^j·n_i, which gives the geometric sum. This is SdW Lemma 4 / Cor. 5 in run form. |
| 4 | Rhin ceiling: x_min < 18 + 14 log₂K for m ≤ 140, K ≤ x_min·G_m, hence K < 10^32 | **correct** | log₂140 = 7.13 and 13.3·0.46057/ln 2 = 8.84 (13.3·0.46057 = 6.1256 < 9 ln 2 = 6.2383). K = Σk_i ≤ Σx_i ≤ x_min·G_m by item 2 taken around the cycle from the minimum. My exact check: G₁₄₀·(log₂140 + 8.84 + 1 + 13.3·107) ≈ 2.5·10^31 < 10^32, and (c+13.3 log₂K)/K decreases. |
| 5 | Chain recurrence F_H(t) = min_r (F_H(t−r) + b) with height bound Y_i | **correct** | Y_i = H − i + g·F_H(i) + i·2^−71 bounds the height after i runs. The rounding is safe: g is replaced by 0.584962500721156182 > 0.5849625007211561814…, and i·10^−18 > i·2^−71. For r = 1, b = ⌊Y⌋ since k ≤ x. For r ≥ 2, B_r(N) is taken at N ≥ ⌈Y⌉ because x ≤ N ⟺ n < 2^N. The running minimum over larger grid points is valid for the cycle caps, because a cap at N′ covers every cycle minimum below 2^N′. The running maximum at the end makes F nondecreasing, as item 6 needs. |
| 6 | **Cut at several minima:** F_H(M−j+1) + (j−1)·F_H(⌊M/2⌋) < A ⇒ the j-th smallest minimum is ≥ 2^H | **correct** (the new idea) | Cut the cycle at the j minima below 2^H. That gives j arcs with r_s ≥ 1 runs and Σr_s = m ≤ M. Each arc has at most F_H(r_s) odd steps, and together they have exactly K ≥ A. The longest arc is ≤ m−(j−1), and every other arc is ≤ m/2. Since F is nondecreasing, the bound follows. Minima are distinct because the period is least. Absent ranks (j > m) are charged 2^−71 instead of 0, so the test is only more conservative. That is why one run covers every m ≤ M. |
| 7 | Farey bound: for K ≤ B, Λ ≥ (r−sδ) log 2 with neighbours p/q < δ < r/s, rq−ps = 1, q+s > B | **correct** | (K,P) = i(q,p) + j(s,r) with j = qP−pK ≥ 1 because P > Kδ, and i ≤ 0 because otherwise K ≥ q+s > B. **Decisive test:** I recomputed every gap from the continued fraction of δ (best upper semiconvergent), not by a Stern–Brocot walk. I cross-checked by brute force for 14 values of B ≤ 50,000. All six gaps agree. |
| 8 | The six rows at M = 111 (XΛ > 358, 63, 23, 8, 0.210, 10^−11 against < 111, 8.133, 4.133, 2.133, 0.133, 2·10^−43) | **correct** | Reproduced to every printed digit by my checker. Row 5, the tight one, has margin 0.133 against 0.210. At M = 112 row 5 opens (1.133 > 0.210), as reported. |
| 9 | F₇₄(111) = 163,943,734,452,010,228,399 | **correct** (as an upper bound) | My exact-increment value is 163,943,734,452,010,227,504. The author's is 895 larger because of its upward rounding. Both are < q₅. |
| 10 | Conclusion `VerifiedBelow (2^71) → NoMCyclesUpTo 111` | **correct**, computer-assisted | `IsMCycle` counts strict local minima of the T₁ orbit over a least period. These are exactly the odd terms that follow an even term, which is the report's m. n > 2 excludes the trivial cycle. Every m ≤ 111 is covered, including m ≤ 91, so C07's Hercher dependence becomes unnecessary. |
| 11 | Optional shape enumeration: 6,963 (2048 units) and 6,874 (2075 units) shapes pass the Hercher filters; zero survive | **correct as reported; not load-bearing** | The rerun is byte-identical to shapes.txt.gz, and my sums of shapes.log match. I did not re-derive Hercher's Theorem 21 filter, which the certificate does not need. |

## 3. REPORT.md §1: the calibration and Hercher's printed width

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | All seven K bounds of Hercher's 704-unit table and the Corollary 24 and 29 rows reproduce | **correct** (reproduced) | The rerun log is identical to calibration.log. I did not independently re-derive Hercher's Theorems 16, 21 and 23. |
| 2 | At m₂ = 91 the unshifted formula cannot give the printed width 1.11·10^−43 | **correct** | Independent estimate: v = K/G₉₁ ≈ 75.6 at K = 2.05·10^20. The first summand alone is 1/(2^75.6·K·ln 2) ≈ 1.35·10^−43 > 1.11·10^−43. |
| 3 | Repair: x_{i+1} − 1 ≤ δ(x_i − 1), giving the shifted v = 1 + (K−m)/G_m and width 9.31·10^−44 | **correct with caveat** | The shifted growth inequality holds: x_{i+1} ≤ δx_i − 1 + ε ≤ δx_i − δ + 1 because δ < 2 − ε. I did not re-derive the full corrigendum vertex argument with the shift. |
| 4 | Does it matter? | **No.** | The final denominator (7.94·10^21) is reproduced with or without the shift, so Hercher's m ≤ 91 stands. More importantly, the certificate uses none of this (§1). |
| 5 | Sensitivity rows (92 closes at 2^74, 101 at 2^77) and the Benedict comparison | **reproduced; heuristic context only** | These say nothing about the certificate. |

## 4. REPORT.md §3: the finite searches

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | A parity prefix of length w fixes n mod 2^w | **correct** | Standard (Terras). The inverse steps y ↦ 2y and y ↦ (2y−1)/3 are 2-adic units. |
| 2 | ν = −1 + Σ_{i<r} 2^{D_i}(1−2^{d_i})·u_{a_i} with u_a = (2/3)^a; a word with total S ≥ N+t forces bits [N, N+t+Σd) of ν to vanish | **correct** | Re-derived. A rise inverts as y ↦ u_k(y+1)−1, and −1 is the 2-adic fixed point of the odd step. **This is where the +1 enters** (for 3n−1 the fixed point is +1). |
| 3 | The 17 maxima in short.txt (13 pairs N = 123…151,960; 4 triples N = 79, 203, 325, 522) | **correct** | **Independent recomputation.** rises_gmp.c scans every (a, ℓ) or (a₁, d₁, a₂, d₂) exhaustively with a 64-bit window that tolerates the borrow, then simulates each survivor exactly. It has no fragment index and no hash join. It searched every start with S ≥ B−2 and found maximum B with **zero** starts above B. Each witness start was replayed by literal iteration of T in Python. |
| 4 | Further unrestricted maxima used by the long run | **correct where tested** | Exact agreement at pairs 220, 247,533, 384,012, 605,117 and 647,476; triples 122, 269, 358, 432, 498 and 697; and four-rise 72, 74, 76, 78, 80, 120, 125 and 198. The four-rise values come from rises256.c and rises_wide.c, generic r-rise searches in exact 256- or 320-bit 2-adic arithmetic. |
| 5 | The cycle-only caps S ≤ N for (4,78), (4,81), (4,120), (4,125), (5,78) | **correct** (independently confirmed) | Every odd n < 2^N whose first 4 or 5 runs exceed N was found and followed literally below 2^71. The distinct counts are 38,841, 43,364, 144,301, 162,687 and 748,937, and none failed. The longest descents were 630, 709, 1,209, 1,268 and 693 steps from the start. The author's counts (46,591 and so on) include duplicates, so they are not comparable. |
| 6 | Cap (5,120) | **gap: one implementation only** | My exhaustive search would need about 10^12 window tests, far beyond the light-compute budget. |
| 7 | Pairs 971,691 to 5,888,465 (6 values), triples 1,129 to 36,078 (11 values), four-rise 320, 527 and 852 | **gap: one implementation only** | My O(N²) pair scan at 5.9·10^6 bits, and the quartic triple and sextic four-rise loops at these sizes, would take hours to days. direct.cpp covers only the 17 short values, and witnesses.cpp proves only attainability (lower bounds). The upper bounds, which are what matter, rest on two.cpp, three.cpp and four.cpp alone. |

## 5. What m ≥ 137 rests on

A back-trace of the M = 136 proof (trace_used.py) shows 37 grid entries in use. I recomputed 16 of them independently. The other 21 are the items in rows 6 and 7 of §4. Variants of the data, all run through my checker:

| Data set | Bound |
|---|---|
| The 17 short maxima | m ≥ 112 (matches) |
| Marshall's Lean grid values (105 pairs, 6 triples) / Alick's 97 pairs | m ≥ 115 / m ≥ 104 (match rows 2 and 1 of the author's table) |
| Author: all pairs and triples / plus four-rise / plus four-rise caps / plus all caps | m ≥ 129 / 134 / 135 / **137** (match all six rows) |
| Author's data without the (5,120) cap | m ≥ 136 |
| Author's data without the four-rise values ≥ 320 | m ≥ 134 |
| Author's data without the pairs > 151,960 and triples > 522 | m ≥ 122 |
| **Only what this referee recomputed** (24 maxima and 5 caps) | **m ≥ 119** |

So every intermediate claim between 112 and 137 depends on single-implementation numbers, except m ≥ 119.

## 6. Sign test (3n−1)

Where the sign enters:
1. **The rise law.** For 3n+1, odd steps send n+1 to (3/2)(n+1), and the 2-adic fixed point is −1. For 3n−1 they send n−1 to (3/2)(n−1), the fixed point is +1, and the residue ν becomes −ν. The maxima B_r(N) are therefore different numbers, and for 3n−1 the start 1 rises forever, so even B_1(N) is infinite unless 1 is excluded.
2. **The cycle identity.** Λ = Σ log(1+1/(3n)) > 0 puts P/K above δ, so the Farey step uses the upper neighbour r/s. For 3n−1, Λ = Σ log(1−1/(3n)) < 0: the cycle 5→7→10 has (P,K,m) = (3,2,1) with 3 ln 2 − 2 ln 3 = −0.118, and the 17-cycle has (11,7,2) with Λ = −0.066. The mirror needs the lower neighbour, which is symmetric in strength.
3. **The verification input.** Bařina's check is a 3n+1 fact. Its mirror ("every n < 2^71 reaches 1 under 3n−1") is false, since 5 and 17 lie on cycles.

Verbatim test: with items 1 and 2 mirrored, the argument becomes a correct conditional theorem about 3n−1. It says that if every 3n−1 orbit below 2^71 reached 1, no other 3n−1 cycle would have few valleys. The mirror's real cycles, with minima 1, 5 and 17 (all below 2^71), do not contradict that statement. With the true mirror input the hypothesis fails, so the argument cannot run. **It therefore cannot prove anything false about the mirror.** All of its sign-specific force comes from the computer check (item 3) and the cycle-only descents, which are the same kind of fact. That is appropriate for a result that only claims a consequence of verification. I reran audit.py's mirror orbits: (1,1,0), (3,2,1) and (11,7,2) are confirmed.

## 7. Prior art

The author claims no novelty or priority, so I did no web search. Against the public claims listed in the request (none refereed):

- **m ≥ 112 duplicates Marshall's claimed m ≥ 112** (Lean, unrefereed) and exceeds Alick's m ≥ 102. What is new here is the route: a short, replayable certificate from refereed inputs only, cross-checked by three implementations of its finite part.
- **m ≥ 137** exceeds Alick (102), Marshall (112; "m ≤ 127 computed"; the README now reports 133) and the claims of 122 and 130. It equals the third-party claim of 137 and is below the claim of 169. It therefore duplicates or is exceeded by existing public claims, and it should be credited accordingly if it is ever cited.

## 8. Gaps and fixes

1. **(Serious, for 137 only.)** Twenty-one load-bearing finite inputs have one implementation: two.cpp, three.cpp and four.cpp. A second implementation of those upper bounds, or a checkable certificate format, is needed before C07 cites 137. Until then, record "m ≥ 137, computed, not independently replicated" and "m ≥ 119, independently replicated".
2. **(Wording.)** REPORT.md calls 137 "the largest certified lower bound". "Computed" is accurate. "Certified" fits only the 112 certificate.
3. **(Inputs, unchanged from today's C07.)** The proof is conditional on Bařina's 2^71 and on SdW Lemma 12 (Rhin's Proposition was not reopened). Without the Rhin ceiling, row 6 does not close.
4. **(Minor.)** The shifted calibration argument in §1 is the author's own repair and was not re-derived in full here. It is immaterial to every conclusion.
5. **(Not a Lean theorem.)** `NoMCyclesUpTo 111` stays a computer-assisted statement. A Lean version would need the 17 maxima certified in Lean.

**Recommendation for C07:** raise it to "no nontrivial cycle has at most 111 local minima". Make it conditional on the published 2^71 check and SdW Lemma 12, and cite this certificate and its replication. Hercher becomes context rather than a premise.

## 9. Reproduction

### 9.1 The author's scripts, rerun unchanged

The directory was copied to a scratch build folder (since removed), and each command ran exactly as in REPORT.md §5. Eight jobs ran concurrently on a 14-core Mac, so the times are inflated. Logs are in `logs/`.

| Command | Result | Time |
|---|---|---|
| `sh build.sh` | builds (only gmpxx deprecation warnings) | 3.7 s |
| `python3 replay.py short` | 17 maxima regenerated; "Excluded through 111"; all assertions pass | 6.5 s |
| `./direct < short.txt \| diff -u short.txt -` | identical | 141 s |
| `./witnesses < rises.txt` | 314 exact witnesses replayed | 5.5 s |
| `python3 audit.py` | lean.txt and computed.txt agree; brute force through N = 22 gives (26, 28, 34); mirror orbits as reported | 5.7 s |
| `python3 certificate.py` | output byte-identical to certificate.log: 103, 114, 128, 133, 134, 136 | 4.9 s |
| `python3 calibration.py` | identical to calibration.log | 3.0 s |
| `python3 shapes.py local-shapes.txt`, then compare with shapes.txt.gz | identical | 29.5 s |
| `python3 replay.py lean` | 111 Lean-grid maxima regenerated; "Excluded through 114" | 57.7 s |

`replay.py full` (about 2 hours, including the four-rise searches at 527 and 852 and both five-rise descents) was **not** rerun, because it is outside the light-compute budget.

### 9.2 The referee's independent scripts

All are in `experiments/reviews/review-m-cycle-137/`. `run_all.sh` lists the commands.

| Script | What it does | Output |
|---|---|---|
| `brute_small.py` | literal T over every odd n < 2^N, N ≤ 18, r = 2…5 | matches both search programs at every N tested (and at N = 22: 26, 28, 34, 37) |
| `rises_gmp.c` | exact B₂ and B₃ by exhaustive window scan plus exact simulation; optional work split | the 17 short maxima: all equal; 0 starts above the claim (`logs/indep_short.log`), 0.9–70 s each; extra values in `logs/indep_extra.log` |
| `replay_witness_literal.py` | replays each found maximiser by literal T | 19 of 19 attain the claimed value (`logs/witness_literal.log`) |
| `rises256.c`, `rises_wide.c` | generic r-rise search in exact 2-adic arithmetic (256 or 320 bits); "cycle" mode follows every start with S > N literally below 2^71 | four-rise 72…198 equal; caps (4,78), (4,81), (4,120), (4,125), (5,78) confirmed with no failure (1.5–42 s wall over 14 processes) |
| `indep_certificate.py` | exact rational checker of §2 (decimal-enclosed δ, continued-fraction gaps, chain, cut ranks, Rhin ceiling) | short set: excluded through 111. Author's full data: excluded through 136. Referee-only data: excluded through 118 (`logs/variants.log`) |
| `trace_used.py` | lists the grid entries each proof uses | 17 for M = 111; 37 for M = 136 |
| `misc_checks.py` | constants: e^{0.46057} vs 1.000001δ, 13.3·0.46057 vs 9 ln 2, the (K,P) candidate (XΛ = 0.2102), shape totals | all as stated (`logs/misc_checks.log`) |

**Budget note.** Two of my pair runs exceeded the two-minute target: 605,117 bits took 392 s and 647,476 bits took 705 s of wall time, under machine contention. They are not needed for the m ≥ 112 verdict. Memory stayed under 100 MB per process, and the folder is 372 KB.
