# Referee report: N252 (three affine hits on a high climb), with N247/W176, answering note #1235

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** N252 at map revision 1106, created 2026-12-15T05:04Z ("Three affine hits on a high climb force periodicity, and bounded menus on escape force two local growth rates"; Sections 1–5 and its script). N252 has no separate W document; its map text is the proof. N247 at revision 1106 and its document W176 v1. Context only: N248 and N249 (revision 1106), W177 v1, W179 v1, N171, W148, and collatz-check's note #1243 on N252. I could not find note #1231 in my inbox. I take its "three-hit rigidity" to be N252 Section 1, which states it in full. The earlier gating report is experiments/reviews/review-regroup-N174-N243.md. I wrote no map items, docs or notes.
**Evidence:** I extracted N252's script and N249's script verbatim and ran them unchanged. I ran W176's circle176.py unchanged, copying it from collatz-solver. I also wrote five independent scripts (section 7). Everything is light compute: the longest run took 129 s for three processes in parallel, each under 20 MB.

## 0. Verdict in one paragraph

**The mathematics of N252 is correct, and every number in it reproduces.** Section 1 is the key lemma. Suppose a climb rises from x to Y in h steps, with Y > 3(x+1)·9^n. Then any single affine rule that predicts three of the first n window endpoints to within half a unit forces the parity blocks between those three dates to be powers of one word. I re-derived this line by line. I also tested it exactly on about 15 million triples (3x+1, 3x−1 and the 5x+1 analogue): **no counterexample above the threshold**. The threshold is safe by a factor of about 370: the first non-commuting hits appear at about 1/366 of it. Sections 2–4 are also correct: the passage to recurrent words, the "least period ≤ M" step and the equal-frequency contradiction. The constant log n / log(log₂3) is a correct asymptotic for a fixed seed, but the o(1) is very slow; at n = 10⁶ the proof gives 18–19 lines, not 30. **What N252 does not do is close the gap the regroup report flagged.** It is a *lower bound on how many prediction rules a climb needs*, and real climbs pass it easily. A converging 3x+1 orbit, 2^100 − 1, needs only 2 rules for 16 starts, far above threshold. The 5x+1 orbit of 7, believed divergent, needs about n/2. Section 1's conclusion also does not depend on the actual destination values: random destinations with the same far parity give the same rigidity. The argument is **sign-blind** (it holds verbatim for 3n−1 and, with 25ⁿ, for 5n+1), as the author says. It therefore cannot by itself exclude an escape. It "covers" the fast-climb case only in that its obstruction is defined there with no low-visit or Diophantine input. It does not force descent, because no reverse bound (escape ⇒ few rules) exists. **No threshold changes:** N252 has no verification threshold, and the Lean F1–F6 values (2075, 3781, 28955, 44247 × 2^60) and W85's cutoff are untouched. Nothing here allows 3781 → 2331.

## 1. N252 Section 1: finite rigidity (the three-hit lemma)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | y_{h+i} = m′_i(Y + R′_i), 0 ≤ R′_i ≤ (2^i − 1)/3; at a hit, \|m_i − (m_h/Y)L(y_i)\| ≤ m_i(R′_i + 1/(2m′_i))/Y ≤ 3^n/Y | **correct** | Re-derived: divide the odd step by its multiplier; m_i ≤ (3/2)^i, 1/m′_j ≤ 2^j. The sharper bound is (5/6)·3^i/Y. |
| 2 | The determinant with columns 1, y_i, m_i lies in 2^{−n}ℤ and is at most 3(x+1)(3/2)^n·3^n/Y, so it vanishes when Y > 3(x+1)9^n | **correct** | Denominators divide 2^{n−1}, and y + 1 grows by at most 3/2 per step (for 3y−1 also). **Exhaustive test:** across all hit triples at ratio Y/(3(x+1)9^n) > 1, det = 0 every time (632,419 hits for 3x+1 and 618,800 for 3x−1 in the main run; 0 nonzero). |
| 3 | Zero determinant ⇔ (s−1)c = (t−1)b ⇔ the block maps commute | **correct** | Re-derived by substitution (m_j = s·m_i, m_k = ts·m_i). The author's script checks the algebra on all 16,388 splits (170 commute per sign). I confirmed the count independently: Σ_{n≤10} Σ_j 2^{gcd(j,n)} = 170. |
| 4 | Equal block maps ⇒ equal words; commuting words are powers of one word | **correct** | Injectivity is the Terras–Everett parity-vector bijection: the map fixes the residue mod 2^d. The second part is Lyndon–Schützenberger. Neither step needs "distinct source states", which the text assumes but does not use here. |
| 5 | Main claim: three half-unit hits by one line (shared across counts) at Y > 3(x+1)9^n force UV = VU | **correct** | **My exhaustive exact test** (three_hit.py, exact rationals; a triple is hittable iff the middle point's chord deviation is within the weighted tolerances). It covers every x ≤ 2^15, climbers 2^k − 1 (k < 48), 300 random 40–100-bit seeds and 400 adversarial lifted words u·1^k·u, with h up to 260. **0 non-commuting hits above threshold** (3x+1: 2.55 M triples; 3x−1: 2.50 M; 5x+1 analogue with 3(x+1)25^n: 7.34 M). |
| 6 | Near-misses at the threshold | **threshold is safe, not sharp** | Searching down to ratio 9^{−6}: the largest ratio at which a non-commuting triple is still hit is **0.00273** for 3x+1 (x = 609, h = 53, blocks "1","0"), **0.00268** for 3x−1 and **0.00042** for 5x+1 (25^n version). There are hundreds of thousands of violations below these ratios, so the hypothesis is genuinely needed, but the constant could be improved by a factor of about 9^{2.7}. |
| 7 | Tolerance E allowed if 3 → 3(E + 1/3); with Y > 6(x+1)9^n, E = Y/(6(x+1)9^n) | **correct with fix (wording)** | Algebra re-derived. Of 1.06 M exact tests at this E, 0 were non-commuting. But "error proportional to Y" hides that the constant is 1/(6(x+1)9^n). The allowed *relative* error is exponentially fine in n, far below the natural relative size of corrections (about 1/x; section 5 below). Please state the constant. |
| 8 | One line hitting i₁ < … < i_s ⇒ [i₁, i_s) periodic with period ≤ i₂ − i₁ | **correct** (in fact an exact power ρ^e) | Apply row 5 to (i₁, i₂, i_k) for each k. |

## 2. N252 Section 2: from lines to periodic pieces, and the constant

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Greedy rounds: ≤ M periodic pieces of period ≤ 2M plus ≤ 2M² + 3M other letters | **correct** | Pigeonhole on 2M + 1 dates. Each round removes one line for good. Count: M(2M + 1) + 2M. |
| 2 | Size bound ℓ ≤ log₂(x+1) + f·a + α·p for a piece with distinct y_a ≠ y_{a+p} | **correct** | Shared parity bits give y_a ≡ y_{a+p} mod 2^{ℓ−p}. Tested on 509,834 maximal periodic runs (period ≤ 8) of 3x±1 orbits: the largest value of ℓ − bound is −1.585. |
| 3 | Recursion d′ ≤ αd + log₂(x+1) + 4αM + 1 and (2) | **correct** (4αM can be 2αM, since a + p ≤ i₂) | Iteration re-derived. |
| 4 | M ≥ (1 − o(1)) log n / log(log₂ 3) for a fixed seed; n of order log(y_h/x); logarithmic in h for exponential growth | **correct, with a slow o(1)** | Inverting (2) exactly: at x = 1 the smallest M allowed is 3, 6, 19, 33, 76 for n = 10², 10³, 10⁶, 10⁹, 10¹⁸, against 10.0, 15.0, 30.0, 45.0, 90.0. For realistic n (about 0.18h) the proved bound is 1 to 3 lines. |
| 5 | "No growth rate, distinctness beyond the tested starts, or Diophantine estimate enters (2)" | **correct** | Only the 2-adic repetition bound is used, the same mechanism as W148's valuation step and W106. |
| 6 | Example: 133-bit seed, h = 118, 14 windows of one count, exactly 5 lines | **correct** | Script reproduces "118 14 133 274738666217158407 5". *Independently*, I computed the exact half-unit minimum menu by Helly's theorem (a set is hittable iff every triple is) and a subset DP. It is **5** at n = 14, and still 5 at n = 16 in the shared model. |

## 3. N252 Section 3: passage to recurrent factors

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Windows from one occurrence of a recurrent word u to a later one have constant odd count; escape makes (1) hold with x := y_D | **correct** | Sliding removes w[D+i] and adds w[D′+i], the same letter. y → ∞ on any escape: each value is visited once, so only finitely many dates lie below any bound. |
| 2 | So every recurrent word splits as in Section 2 (per-type menus of M lines) | **correct** | At fixed count every affine formula is q·L for some L, so Section 1 applies verbatim. |
| 3 | An infinite periodic word with all factors recurrent has least period ≤ M | **correct** | Some line has ≥ n/M hits. If all gaps were ≥ p, then (hits − 1)p ≤ n − 1, as #1243 also notes. The root of the first gap divides every gap and is shorter than p, and Fine–Wilf then contradicts primitivity. |
| 4 | Two-sided words with recurrent factors have periodic tails (P = lcm(1..2M)) | **correct** | At most 2M² + 3M + MP mismatch positions per finite window, so finitely many overall. |

## 4. N252 Section 4: why a change of frequency is necessary

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | On an escape liminf A_i/i ≥ θ = log₃2, so for each n some recurrent length-n word has > θn ones | **correct** | Additive log terms are o(i) since y → ∞. Non-recurrent words occur only finitely often, and θ is irrational. |
| 2 | Some fixed expanding primitive word ρ (|ρ| ≤ 2M, frequency > θ) has arbitrarily long recurrent powers | **correct** | Frequencies with denominator ≤ 2M stay a fixed gap below θ; the counting is re-derived. |
| 3 | Maximal left extensions, boundaries → ∞, two-sided limit with a mismatch; Section 3 makes the left tail periodic | **correct** | A bounded boundary would give an eventually periodic parity tail, hence a cycle (2-adic agreement at every depth). |
| 4 | Equal frequencies ⇒ F_C(a) ≠ b (otherwise AC = CB and the whole limit is periodic) | **correct** | Exhaustive check over |A| = |B| ≤ 4 with equal counts and |C| ≤ 4 (3,038 cases): F_C(a) = b exactly when AC = CB. |
| 5 | The intercepts of A^k C B^{m−k} are b − sλ^m a + λ^{m−k}(F_C(a) − b) | **correct** | Verified exactly for m = 3 on all 3,038 cases. |
| 6 | Two occurrences u < v with v ≥ 2u ⇒ intercept error ≤ (v+u)/(2(v−u)) ≤ 3/2; M + 1 words more than 3 apart need M + 1 lines | **correct** | Elementary; re-derived. |
| 7 | So bounded per-type menus ⇒ two recurrent periodic tails with frequencies differing by ≥ 1/M², one expanding; rate gap ≥ (log 3)/M² | **correct** | This is a necessary condition for a *simple* escape only. The text says so ("Both are necessary conditions"). #1243's application to W179's 011/101 family (uniform frequency 2/3 ⇒ unbounded per-type menus) is a correct use. |

## 5. Gating tests from review-regroup-N174-N243

1. **Normalisation control: the obstruction only exists at extreme precision.** It is not an artefact of endpoint scaling: Section 1 already divides by the multiplier. But it only bites at extreme precision. The trivial rule "endpoint ≈ q_i·y_i" (one line, L(u) = u) has worst relative error about 1/x on every climb I tried (8.7e−19 = 1/x on 2^60 − 1; 6.2e−61 on 2^200 − 1). The determinant needs relative accuracy 1/(6(x+1)9^n) (4.2e−29 and 4.6e−96 there). At any fixed multiplicative tolerance, one rule suffices on every high climb. The result is therefore about *exact* integer prediction, i.e. about the parity structure. It says nothing about scale-aware descriptions.
2. **Shuffled-destination control: the lemma is a statement about the source segment.** Permuting the real destinations destroys almost all hits (1 hit in 6,733 triples). But replacing each destination by round(m′_i(Y + R̃_i)), with R̃_i random in the allowed envelope, gives 339 hits, **all commuting**, above the threshold adjusted for rounding (4(x+1)9^n). So Section 1 uses the destination only through the far window's parity multipliers and a crude envelope. The rigidity is a fact about the source segment (the parity-vector bijection), not about where the orbit goes.
3. **Two-sided reality control: converging and divergent orbits both pass easily.**
   - *Converging orbits.* At the author's n = ⌊log₉(Y/(6(x+1)))⌋, the converging 3x+1 orbits of 2^60 − 1 and 2^100 − 1 need exactly **2** rules for 10 and 16 starts. The 3x−1 orbits of 2^60 + 1 and 2^100 + 1 also need 2.
   - *Believed-divergent orbit.* The 5x+1 orbit of 7 has hit triples in only 2/35, 21/680, 52/4,495 and 79/18,424 of cases at h = 300, 600, 1,000 and 1,500, so it needs nearly n/2 rules.
   - *Generic orbits.* Random 256-bit seeds never even reach the hypothesis, since their peaks are below 4,374x.

   Both kinds of orbit satisfy N252, so menu size cannot be what forces descent.

**Does N252 cover the "fast climb with few low visits" case?** Only in the weak sense. Its obstruction holds there unconditionally, with no low visits, no ceiling and no Chudnovsky input, which is new compared with W170/W173/N249. But it is again a lower bound on description complexity. The regroup report's structural objection applies unchanged: closing the case needs the reverse statement, "a path that never descends needs few rules". N252 does not supply it, and says so.

## 6. Sign-blindness and controls

- **3n−1: the argument holds verbatim.** Section 1 holds with R′ ≤ 0 and absolute values. My exhaustive run found 0 violations above threshold, and the near-miss profile is identical (0.00268 against 0.00273). Sections 2–4 use only the parity-vector bijection, y → ∞ and θ, all sign-free.
- **The mirror gate is not violated.** The mirror's cycles through 1, 5 and 17 are bounded, so they never satisfy the escape hypothesis, and Section 5 correctly notes this. **The sign enters nowhere.** The only arithmetic used is that the multiplier is odd (injectivity) and the growth constants.
- **5n+1 is the decisive control for escapes.** The same proof works with 9^n replaced by 25^n (my re-derivation: y + 1/3 grows by ≤ 5/2 per step and R′ ≤ (2^i − 1)/5). It passed 7.34 M exact tests. 5n+1 has orbits believed to diverge, such as 7, and these satisfy every conclusion of N252: their rule counts grow. So N252 is consistent with genuine escapes and cannot exclude one alone.

**N247 / W176, for context.**
- circle176.py reproduces the table exactly: minimum fixed-slope counts 5, 22, 146 and 271, and one fitted line in each case.
- N249's script reproduces [332, 52, 92] and 8 → 14 at count 27.
- These collapses are consistent with N252. W176's examples have y_h/(3(x+1)) ≈ 1/3, so N252's hypothesis fails even at n = 0, and one line is allowed.
- N252 thus explains *why* W176/N248 needed low climbs. It does not conflict with them.

**Prior art (brief).** The ingredients are classical:
- the parity-vector bijection and affine formula (Terras 1976, Everett 1977);
- commuting words are powers of one word (Lyndon–Schützenberger 1962);
- Fine–Wilf (1965).

A quick search found no published "three hits force commuting blocks" statement or menu-size framing. The novelty is in the combination. Inside the project, the 2-adic size bound of Section 2 is the same mechanism as W106/W148. N171's bounded-dictionary exclusion (Subspace Theorem, still unrefereed) is a natural partner for Section 3's decomposition. Whether the two combine to exclude bounded per-type menus outright is open, and I did not check it.

**Thresholds and numbers.**

| Number | Status |
|---|---|
| Y > 3(x+1)9^n (Section 1) | **proved**; empirically conservative by about 366× |
| E = Y/(6(x+1)9^n) | **proved**; state the constant |
| 2M² + 3M letters, period ≤ 2M, (2) | **proved** |
| (1 − o(1)) log n / log(log₂ 3) | **proved asymptotically for a fixed seed**; slow o(1) |
| 1/M² frequency gap, (log 3)/M² rate gap | **proved**, conditional on the bounded per-type menu hypothesis, as stated |
| 16,388 / 170 per sign; 133 bits, 118, 14 windows, 5 lines | **reproduced** |
| Lean F1–F6 (2075, 3781, 28955, 44247 × 2^60); W85 cutoff | **unchanged.** N252 has no verification threshold, so nothing replaces 3781 with 2331 or any other value. |

**Corrections for the author:**
1. State E's constant 1/(6(x+1)9^n), i.e. relative precision.
2. Drop "distinct source states" from the triple test, or say it is used only in the size bound.
3. Optionally use 2αM in the recursion.
4. Add the reality control (2^100 − 1 needs 2 rules) and the 5n+1 control to Section 5.
5. Say plainly that Section 1's rigidity holds for arbitrary destinations of the right far parity, so it constrains the source segment, not the destination dynamics.

## 7. Reproduction

All files are in experiments/reviews/review-N252/: the author's scripts in author/ (verbatim), mine in mine/, outputs in out/, and item texts in src/.

| Script | Source | Output (out/) |
|---|---|---|
| author/n252_controls.py | N252 §5, verbatim | "1 16388 170", "-1 16388 170", "118 14 133 274738666217158407 5" (2.0 s) |
| author/n249_w175.py | N249 §4, verbatim | totals [332, 52, 92]; count 27: 81, 8, 14 |
| author/circle176.py | W176 (collatz-solver overlap/), copied unchanged | 12 19 45 5 / 53 84 177 22 / 359 569 1150 146 / 665 1054 2121 271; all asserts pass |
| mine/three_hit.py K sign | independent | three_hit_{3p,3m,5p}.out: 0 non-commuting hits above threshold; det = 0 on all hits; E-version 0 bad |
| mine/three_hit_nearmiss.py K sign slack ncap X | independent | nearmiss_*.out: first violations at ratio 0.00273 (3x+1), 0.00268 (3x−1), 0.00042 (5x+1) |
| mine/reality.py | independent | reality.out: hit-triple counts on real climbs and 5x+1 seed 7; inversion table of (2); size bound on 509,834 runs (max excess −1.585); Section 4 algebra on 3,038 cases |
| mine/exact_menu.py | independent | exact_menu.out: exact minimum menus of 2 (2^60 − 1, 2^100 − 1, 3x−1 2^60 + 1, 2^100 + 1) and 5 (N252 example, n = 14 and 16) |
| mine/controls.py | independent | controls.out: normalisation (relative error of L(u) = u equals about 1/x); envelope destinations 339 hits / 0 bad; permuted destinations 1 hit / 0 bad |
