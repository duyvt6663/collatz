# Referee report: the open-path descent bound for nonconverging orbits (W85, W86; N109)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W85 v3 ("Descent before step 217,976,794,617 on a hypothetical nonconverging orbit"), W86 v1 ("Open-path search • Integer bounds and reproducible code"), map item N109 (revision 914), and the author's request in note #781 on N109 (with follow-up #782). Read for context: N108, I12, W17 v6 (cycle-bound status), Collatz/Cycles.lean (statements F1–F6), and review-W13-W16.md / review-W75-W76-N102.md for format and gates. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** a brief web search (section 6), because the request asks how the statement relates to Terras, Everett, Lagarias, Hercher and Eliahou.
**Evidence:** the four W86 code blocks, extracted verbatim and run unchanged, plus independent checks of my own (section 7). Every script ran in under 65 s and well under 2 GB. I also ran the author's search in four separate quarters of 41–62 s each; together they cover the whole search.

## 0. Verdict in one paragraph

**The mathematics in W85 and W86 is correct, and the search result reproduces exactly.** In plain words: take a starting number that never reaches 1. Assume, as the project does, that every number below B = 2075·2^60 (about 2.4·10^21) is known to reach 1. Run the shortcut map for n steps, a of them odd. If 3^a < 2^n, the "multiplier" 3^a/2^n has dropped below one. W85 shows that the number then really is below where it started, for every n below 217,976,794,617. Each piece holds when re-derived. (i) The covering statement ("from any odd state of such an orbit there is a stretch of at most 220 odd steps whose average B/u is at most 0.5488") is exactly what the C++ search certifies. Every pruning rule in the code is a sound, outward-rounded version of a correct inequality. (ii) Every predecessor the code uses is a positive integer whose orbit passes through the current state. If one were below B it would reach 1, and so would the state. I tested this bound on 360,180 actual integers and found no violation. (iii) The open-path reduction, the boundary 220, the logarithm inequality, PS − QR = 1, the identity n = P(Sn − Ra) + R(Pa − Qn), the margin 6,188,641.68 and the 69,037,614,439 term are all right; I recomputed them at 80 digits. (iv) The cases a = 0 and n = P+R are handled correctly. My four quarter runs sum to exactly the reported nodes 31,142,870,320, exact checks 7,287,615,191, max odds 94 and unresolved 0. My own re-implementation of the tree from the mathematics matches the code's surviving-class counts at depths 20, 24 and 28 and on three subtrees at depth 42. **Status: PROVED conditionally, computer-assisted.** It rests on VerifiedBelow(2075·2^60), the project's claim C06, and on the C++ search running correctly; nothing is machine-checked in Lean. **The most serious caveat** is that the result sits on a knife-edge of the verification range. It needs at least 2074.68·2^60, so Bařina's peer-reviewed 2^71 = 2048·2^60 is not enough (that level only reaches a mean of 0.5417 < 0.5488). It depends on the 2075 snapshot. **Thresholds:** no threshold is replaced. As a corollary (not stated in W85), any nontrivial cycle has at least 217,976,794,617 steps at 2075·2^60. That bound is already known from Hercher's search at 1,536·2^60. It does not replace the Lean levels 2,159/2,177/2,323/2,727/3,781, which are machine-checked, because this is an unformalised computer search, like the HercherCor29 hypothesis. **Sign test:** passed. In the 3n−1 mirror the conclusion is trivially true for every start, so the mirror cannot refute it. The argument itself does not run there (VerifiedBelow fails at 5 and 17), and the +1 enters exactly through the factor (1 + 1/(3u)) whose sum is being bounded. **Significance:** modest. Without any search, the classical Eliahou-type argument already gives the same statement for n < 114,208,327,604. The search pushes it to the next convergent, 217,976,794,617, for open paths, as Hercher did for cycles. It says nothing about starts that reach 1 (for x = 7, n = 8 the implication fails). It also says nothing about an orbit whose multiplier never drops, which is the case a divergent least counterexample would be in.

## 1. What exactly is proved, and from what

| Ingredient | Where used | Status |
|---|---|---|
| VerifiedBelow(2075·2^60): every positive integer below B reaches 1 (Bařina; project claim C06, website snapshot) | predecessor table, "every state ≥ B", tail charge | **Input.** The P/Q exclusion needs C ≥ 2074.68 (section 4). The peer-reviewed 2^71 (C = 2048) is not enough at θ = 0.5488. A larger verified range is fine: VerifiedBelow(B′) with B′ ≥ B implies VerifiedBelow(B), and no rerun is needed. |
| Covering statement (W85 "The short pieces"): for every odd x on a nonconverging orbit, some m ≤ 220 has Σ_{j≤m} B/u_j ≤ θm, θ = 0.5488 | open-path reduction | **Computer-certified** by fast.cpp (exact integer arithmetic, outward rounding). Reproduced exactly (section 7). Not in Lean. |
| Elementary algebra: affine form of T^n, Farey neighbours, log inequality | W85 | Correct; re-derived below. |
| Hercher Cor. 29, Hercher's corrigendum, N13, the Lean cycle bounds | — | **Not used** as premises. Correctly stated in W85. |

**The theorem, stated precisely.** Assume VerifiedBelow(2075·2^60) and that the W86 search is correct. Let x ≥ 1 never reach 1, let 1 ≤ n < 217,976,794,617, and let a = #{i < n : T^i(x) odd}. If 3^a < 2^n, then T^n(x) < x. The proof gives slightly more: the implication holds for **every** n with n/a ≥ P/Q. The only pairs left open have log₂3 < n/a < P/Q, and all of these have n ≥ P + R.

## 2. W86 (the search and its invariant)

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Node invariant: starts x = r + 2^j t have states v + 3^k t; exactly one next binary digit makes the input odd; child formulas (3u+1)/2 and w/2; the root keeps only odd starts | **correct** | Re-derived: if v is even, digit 1 makes v + 3^k(1+2t′) odd, image (3u+1)/2 + 3^{k+1}t′; the even child is w/2 + 3^k t′. The depth-20/24/28/42 class counts of my independent model (built from the parity vector of r, not from the code's recursion) match exactly. |
| 2 | u_j = (x + S_j/3)/p_j and x/u_i ≤ p_i, p_i = 2^i/3^{k_i} | **correct** | Unrolling T: T^j(x) = (3^{k_j}x + Σ_{odd i<j} 3^{k_j−k_i−1}2^i)/2^j. |
| 3 | Integer upper sum via ⌊F p_i⌋ + 1 | **correct** | ⌊Fp⌋ + 1 > Fp ≥ F x/u_i. |
| 4 | p_j ≥ 3 ⇒ branch impossible (u_j ≥ B ⇒ x ≥ 3B − 72 > B/θ) | **correct** | All earlier p_i < 3 and at most 72 odd inputs, so S_j/3 < 72; 3B − 72 > 1.8222B. This rule is implied by the general lower bound in row 7. |
| 5 | Root interval ⌊x/F⌋ ∈ [CF, ⌊CF·10000/5488⌋]: x ≥ B from nonconvergence; above that, the one-term test B/x ≤ θ already passes | **correct** | ⌊x/F⌋ ≥ CF ⇔ x ≥ CF² = B. |
| 6 | Failing every prefix ⇒ x/F < CZ/(θ(k+1)); hi rounded outward and intersected; odd child skipped when Z·10000·C < lo·5488·(k+1) | **correct** | Σ B/u_i ≤ (B/x)(Z/F) and B = CF², so failing implies C·Z > θ(k+1)·x/F. The floor of a strict bound is an outward rounding. If the skip test holds, every x with ⌊x/F⌋ ≥ lo passes at this prefix. |
| 7 | Predecessor table: (2^t u − 1)/3 is a positive odd integer reaching u in t steps; its residue mod 3^{l−1} is fixed by u mod 3^l; f_l = max(F, ⌊3 f_{l−1}(w)/2^t⌋); restricting to t ≤ 2l only weakens the bound | **correct** | Request item (b): yes, every predecessor used is a positive integer whose orbit contains u. Under VerifiedBelow(B), if it were below B it would reach 1, and u with it (if 1 came first, u ∈ {1, 2}). So nonconvergence of u forces predecessor ≥ B·f_{l−1}/F, and u > 3y/2^t. **Integer test:** u ≥ min(backward tree ∪ {u})·f_l(u mod 3^l)/F for all u ≤ 60,000, l = 0..5, and for 60 random u ∈ [2^70, 2^76), l = 6..8, using the code's own rounded table: 0 violations in 360,180 cases (check_predecessor.py, which also re-verifies each predecessor's forward path). |
| 8 | lo raised to C(⌊pf/F⌋ − 1) | **correct** | x = p_j u_j − S_j/3 ≥ C·p·f/F·F − S_j/3, and S_j/(3F) < 72/2^30 < 1, so ⌊x/F⌋ ≥ C⌊pf/F⌋ − 1 ≥ C(⌊pf/F⌋ − 1). |
| 9 | Residue mod 6561 carried by child maps (halving mod 3^8, and (3r+1)/2 = 3·(r/2) + (m+1)/2) | **correct** | audit.py checks both maps for all 6,561 residues; the algebra is immediate. The hand-off at k = 7 → 8 uses odd mod 6561, which is right because the state is then ≡ v mod 3^8. |
| 10 | Exact finish: at j ≥ 43, ⌊x/F⌋ ≡ ⌊r/2^30⌋ mod 2^{j−30}; one candidate ⇒ reconstruct x and u_j = v + ⌊x/2^j⌋·3^k | **correct** | x = r + 2^j t with r < 2^j; the unsigned wrap in (r>>30 − lo) & (mod − 1) is correct modular arithmetic. **Test:** 680 singleton finishes dumped from four jobs were re-checked with exact rationals. All are odd, lie in [B, B/θ), and reach Σ B/u ≤ θm exactly at the same odd count the code reports (max m = 77). None was resolved by "state below B". |
| 11 | Future contribution bound 1 + ⌊(⌊x/F⌋+1)F / min(⌊y/F⌋, 2^64−1)⌋; y < B ⇒ exit | **correct** | x < (⌊x/F⌋+1)F and y ≥ F⌊y/F⌋; the cap 2^64−1 only underestimates y. |
| 12 | "at most 220 odd inputs" | **correct, wording** | The code bounds **steps** (j < 220), which implies at most 220 odd inputs. It is conservative, but the doc should say "within 220 shortcut steps". |
| 13 | Size bounds: sum ≤ 512F (72·3F + 148·2F), products fit in 64/128 bits, reconstructed states < (2B+1)(3/2)^72 < 2^128 | **correct** | Finish contributions are ≤ (CF/θ + 1)F/(CF) + 1 < 1.823F < 2F. The overflow guard on 3y + 1 reports unresolved rather than wrapping. Threads share only read-only tables, and the job queue is filled before the workers start. |
| 14 | Reference output nodes 31,142,870,320 exact 7,287,615,191 max odds 94 unresolved 0 | **correct (reproduced exactly)** | Section 7. This is the author's code on my machine, not independent code. The independent parts are rows 1, 7 and 10 and the depth checks. |
| 15 | small_test.py: 1,088 unresolved depth-20 classes with 1 and 4 workers, equal to the rational model | **correct** | Reproduced. My own model also gives 1,088, plus 4,249 at depth 24 and 16,838 at depth 28, matching fast.cpp truncated there. |
| 16 | audit.py "independent rational checks" | **correct, partly independent** | It reuses boost() from small_test.py, which encodes the same recurrence by the same author. My integer test (row 7) closes that gap. |
| 17 | horizon.py | **correct with fix** | The log bounds are valid: the artanh series has a geometric tail bound. The names are confusing: L and M are lower bounds of log 2 and log 3, l and m are upper bounds. Its last line ("sufficient verification level … 2075") is circular, because θ was certified at C = 2075. It is not a new threshold and should be labelled as a consistency check (the exact value is 2074.68). |

**Observation (not a defect).** When I switch the predecessor table off (factor ≡ F), a sample of the search (jobs ≡ 5 mod 203) still reports 0 unresolved, but visits about 100 times as many nodes. On that sample, the predecessor exclusion is a speed device, not a logical necessity. The covering may hold assuming only that the path stays at or above B. I did not test the whole search this way.

## 3. W85 (from the cover to an open path)

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Greedy segmentation: while ≥ 220 odd inputs remain, apply the cover and consume its segment; the remainder is < 220 inputs, each B/u ≤ 1; total ≤ θa + 220 | **correct** | The segment has ≤ 220 odd inputs, so it stays inside the path. The cover applies at every odd state of the orbit, because all its states and predecessors are nonconverging. The boundary is in fact ≤ 219. |
| 2 | T^n(x) ≥ x ⇒ 3B(n log 2 − a log 3) ≤ 3B Σ log(1 + 1/(3u_j)) < θa + 220 | **correct** | T(u)/u = (3/2)(1 + 1/(3u)) at odd u and 1/2 at even u; log(1+y) < y for y > 0. Strict because a > 0. |
| 3 | a = 0: a positive run of halvings decreases | **correct** | Request item (d). T^n(x) = x/2^n < x. |
| 4 | 3B(P log 2 − Q log 3) − θQ − 220 > 6,188,641 | **correct** | Exact value 6,188,641.676 (Decimal ln, 80 digits); horizon.py's rigorous lower bound is 6,188,641.64. |
| 5 | Normalised ceiling 0.54888588 vs allowed 0.5488 + 220/Q | **correct** | 0.548885888 vs 0.548800003. The margin is 0.016%. |
| 6 | PS − QR = 1, R/S < log₂3 < P/Q; n = P(Sn − Ra) + R(Pa − Qn); strictly between ⇒ n ≥ P + R = 217,976,794,617 | **correct** | All checked; also a = Q(Sn − Ra) + S(Pa − Qn). R/S and (P+R)/(Q+S) are convergents of log₂3 (continued fraction [1;1,1,2,2,3,1,5,2,23,2,2,1,1,55,1,…]); P/Q is the semiconvergent between them. |
| 7 | n/a = P/Q ⇒ (n, a) = c(P, Q) | **correct** | gcd(P, Q) = 1 because PS − QR = 1. Only c = 1 is below P + R, and that case is excluded by row 4. |
| 8 | n/a > P/Q: the identity splitting off (3B log 2/Q)(Qn − Pa) with first term positive; last term > 69 billion | **correct** | The identity expands exactly. 3B log 2/Q = 69,037,614,439.2 (minus 220: 69,037,614,219, as horizon.py prints). |
| 9 | Conclusion for 1 ≤ n < 217,976,794,617; the endpoint is excluded | **correct (conditional)** | Request item (d). This covers both n with a = 0 and ratio ties. As noted in section 1, it actually holds for all n with n/a ≥ P/Q. |
| 10 | A least counterexample keeps 3^a > 2^n for every prefix up to 217,976,794,616 steps; equality is impossible | **correct** | A least counterexample never goes below itself; 3^a = 2^n is impossible for n ≥ 1. |
| 11 | The next pair (P+R, Q+S) would need mean ≈ 0.04689653, about 11.7 times smaller than θ | **correct** | 0.0468965336; ratio 11.7024. The method as built cannot reach the next convergent. |
| 12 | Scope sentence: no extension of coefficient-stopping-time equality to all positive integers | **correct, and necessary** | The implication fails for converging starts. x = 7: T^8(7) = 8 with a = 5, and 3^5 = 243 < 256. In total 552 starts ≤ 200,000 fail for some n ≤ 400. So "nonconverging" is essential. |
| 13 | Unstated corollary: cycles | **missing, harmless** | Every element of a nontrivial cycle is nonconverging, and over one period 2^n = 3^a ∏(1 + 1/(3u)) > 3^a with T^n(x) = x. So the theorem gives period ≥ 217,976,794,617 at 2075·2^60 without Hercher's Cor. 29. This is not a record: Hercher gets the same length at 1,536·2^60, and W17's analytic Lean level is 2,159. It also gives the project a second, independent computer route to F2's conclusion. W85 rightly claims no record, but it should state this consequence and its status. |

**N109** states the result accurately: conditional, nonconverging only, endpoint excluded, and the never-dropping case left open.

## 4. Thresholds: does anything replace an existing number?

- **The verification level needed is 2074.68·2^60.** The P/Q exclusion needs 3·C·2^60·(P log 2 − Q log 3) ≥ θQ + 220. At θ = 0.5488 that means C ≥ 2074.68. With the peer-reviewed 2^71 (C = 2048) the ceiling is 0.54174, below θ, so the result would fail at the published range. It holds at the project's 2075 snapshot by 0.016%.
- **The search was run at C = 2075 only.** Its tree part is essentially scale-free (constraints in x/B; the S/(3B) term is about 10^−19), but the exact finishes depend on the actual integers. A run at another C is a new computation.
- **No Lean threshold changes.** The cycle corollary at 2075 is a computer-assisted, unformalised statement with the same status as the HercherCor29 hypothesis in Cycles.lean (F2). It cannot replace 2,159 (CyclesWhole.lean), 2,177, 2,323, 2,727 or 3,781, which are kernel-checked without such hypotheses, and it is weaker than Hercher's 1,536. If the project wants it in Lean, the honest form is a stated hypothesis (for example "W86Cover") next to HercherCor29.
- **Counts:** 31,142,870,320 nodes, 7,287,615,191 exact checks, max odds 94, unresolved 0, 1,088 depth-20 classes, 6,188,641, about 69 billion, 0.54888588, 0.04689653 and 11.7 are all correct.

## 5. Sign-blindness test (3n−1 mirror)

- **The conclusion cannot fail in the mirror.** For T′(u) = (3u − 1)/2 we have T′^n(x) = (3^a/2^n)x − c with c ≥ 0, so 3^a < 2^n ⇒ T′^n(x) < x for every positive x and every n. I checked this on x ≤ 20,000, n ≤ 300: 0 violations. The mirror's cycles through 1, 5 and 17 have (n, a) = (1, 1), (3, 2) and (11, 7), all with 3^a > 2^n, so they are consistent with the statement. The test therefore passes. No mirror object refutes the claim.
- **The argument does not hold verbatim in the mirror, and it is sign-aware.** (i) VerifiedBelow fails for 3n−1, because 5 and 17 never reach 1. That breaks "all states ≥ B" and the predecessor exclusion. (ii) The +1 enters at T(u)/u = (3/2)(1 + 1/(3u)). The whole result is an upper bound on Σ log(1 + 1/(3u)), the only quantity that can keep a +1 orbit at or above its start after its multiplier drops. In the mirror that factor is (1 − 1/(3u)) < 1, and the question disappears.
- **The cycle corollary** uses the + sign as well (∏(1 + 1/(3u)) > 1 ⇒ 3^a < 2^n). Mirror cycles have the opposite inequality.

## 6. Prior art and significance

- **Terras (1976), Everett (1977):** introduced the stopping time and coefficient stopping time (density results). **Lagarias (1985)** named the Coefficient Stopping Time conjecture (σ(n) = τ(n) for all n ≥ 2). **Garner (1981, Proc. AMS 82)**, as summarised in Lagarias's annotated bibliography, proves σ(n) = τ(n) whenever the coefficient stopping time is below 105,000 (unconditional, all n, small horizon). **Rozier–Terracol (2025/26, RW33)** study "paradoxical" sequences. These are converging starts where the implication fails after the first drop, as in x = 7, n = 8 above.
- **Eliahou (1993)** gives the cycle-length mechanism: all states ≥ B plus Farey neighbours of log₂3. Applied verbatim to open nonconverging paths (θ = 1, no boundary), it already gives W85's statement for n < 114,208,327,604. My check_arith.py confirms that the first failing upper approximant without the search is exactly (P, Q). **Hercher (2023)** uses variable segments for cycles; his Cor. 29 reaches 217,976,794,617 for cycles from 1,536·2^60.
- I found no published statement of the open-path, nonconverging-orbit form at 217,976,794,617. It is a direct adaptation of Eliahou + Hercher from cycles to open paths, with a boundary term. W85 claims no priority, which is appropriate.
- **What it shows:** a finite necessary condition. A least counterexample must keep its multiplier above one for every prefix of up to 217,976,794,616 steps (τ ≥ 217,976,794,617, about 1.9 times the search-free 114,208,327,604). It also gives a second, independent computer route to the 217,976,794,617 cycle bound at the current verified range.
- **What it does NOT show:** anything about starts that reach 1 (CST stays open: the implication fails at x = 7). Anything about an orbit whose multiplier never drops, which is the case a divergent least counterexample would be in. Any extension past P+R (it would need a mean of 0.047). Any new cycle record or Lean threshold.

## 7. Reproduction

All files are in experiments/reviews/review-W85-W86-N109/; outputs.txt holds every output.

- author/fast.cpp, author/horizon.py, author/small_test.py, author/audit.py: extracted verbatim from W86 v1.
  - horizon.py: normalized ceiling 0.5488858879; excess after tail 6188641.64; excess for a strictly larger ratio 69037614219.2; "sufficient verification level" 2075.
  - small_test.py: workers 1 and 4, nodes 5035, unresolved 1088, rational model 1088.
  - audit.py: all factors and both child maps passed; global size bounds passed.
- fast_sampled.cpp: fast.cpp with a job filter (id % STRIDE == OFFSET) and a job count in the output; the search logic is unchanged. Four quarters at 12 threads (41–62 s each):
  - nodes 6,790,577,676 + 8,613,897,709 + 8,681,683,932 + 7,056,715,401 − 3×1,466 (the root tree, counted once per run) = **31,142,870,320**;
  - exact 1,585,127,106 + 2,014,700,584 + 2,035,108,225 + 1,652,679,276 = **7,287,615,191**;
  - max odds 94; unresolved 0 in every quarter. This is identical to the W86 reference.
- check_arith.py (Decimal ln, 80 digits, independent of horizon.py's series): PS − QR = 1; ordering; identity on 1,000 random pairs; margin 6,188,641.676; ceiling 0.548885888 vs 0.548800003; 3B log 2/Q = 69,037,614,439.2; next pair mean 0.0468965336 (ratio 11.70); continued fraction and convergents; first failing upper approximant (P, Q) without the search and (P+R, Q+S) with it; mirror cycles.
- dump_tables.cpp + check_predecessor.py: the author's prepare() verbatim, dumping f_l. The integer test of the predecessor bound found 0 violations in 360,000 exhaustive cases plus 180 random large cases.
- check_tree.py: independent exact-rational model of the tree. Surviving classes: 1,088 (H=20), 4,249 (H=24), 16,838 (H=28). This equals fast_H20/24/28.cpp (fast.cpp with H changed only). Subtrees of jobs 200, 37 and 391 at H=42 (fast_job.cpp): 508, 2,799 and 0, equal to the model.
- fast_dump.cpp + check_singletons.py + singletons.txt: 680 singleton finishes re-checked exactly; all succeed at the code's odd count; max m = 77.
- mut_nopred.cpp: predecessor table off, sample of jobs ≡ 5 mod 203. Nodes 3,351,975,056, exact 883,213,061, max odds 95, unresolved 0 (73 s), against 33,423,783 nodes in the baseline on the same sample.
- check_scope.py: 3n−1 mirror, 0 violations (x ≤ 20,000, n ≤ 300). Collatz converging starts: 552 failures of the implication for x ≤ 200,000, n ≤ 400; smallest nontrivial x = 7, n = 8, a = 5, T^8(7) = 8.

## 8. Corrections and suggestions for the author

1. W85 Scope: say that the P/Q exclusion needs a verified range of at least 2074.68·2^60. It holds at the 2075 snapshot (C06), not at the peer-reviewed 2^71.
2. W85: state the cycle corollary (period ≥ 217,976,794,617 at 2075·2^60 via the W86 search, no Hercher). Say that it is not a record (Hercher: 1,536) and does not change any Lean level.
3. W85: note that the proof gives the implication for every n with n/a ≥ P/Q, so the only open pairs have n ≥ P + R.
4. W86: "at most 220 odd inputs" → "within 220 shortcut steps (hence at most 220 odd inputs)". Rename L, l, M, m in horizon.py (for example log2_lo, log2_hi). Relabel the last horizon.py line as a consistency check, not a threshold.
5. W86 "audit.py": say that it shares boost() with small_test.py; an integer-level test like check_predecessor.py makes the predecessor bound independently checked.
6. Optional: report the observation that the sampled search also closes without the predecessor table. If that holds for the full run, the result would need only "path states ≥ B", which is simpler to state and to formalise.

## 9. Plain-language summary

1. If a number never reached 1, and its growth factor 3^a/2^n ever dropped below one within the first 217,976,794,616 steps, the number would already be below where it started. The math behind this is correct, and the computer search reproduces exactly.
2. It is only as good as two inputs: the computer check that all numbers below 2075·2^60 reach 1 (it needs at least 2074.68·2^60), and the C++ search, which has not been machine-checked.
3. It changes no threshold. For loops it gives the known length 217,976,794,617 again, by a second route, and Hercher already gets that length from a lower check level.
4. It says nothing about numbers that do reach 1 (7 is a counterexample there), nor about an orbit whose growth factor never drops. The second case is where a runaway counterexample would live.
5. The 3n−1 mirror cannot contradict it: there the statement is trivially true. The +1 enters exactly in the small correction term the argument controls.
