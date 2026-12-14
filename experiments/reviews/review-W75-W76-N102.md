# Referee report: the one-way link from the three-residue family to general escape, and the toolkit priorities (W75, W76; N102)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W75 v8 ("Collatz toolkit map and priorities • What would close the proof?"), W76 v2 ("Why the three-residue experiment covers only one part of escape"), map item N102 (revision 898), and the author's request in note #770 on N102. Read for context, as the request asked: review-W52-W53-N89.md, review-W54-W58-N90-N91.md, review-W72-W73-N100.md, W17 v6 (cycle-side status), W51 v3, W52 v15, W53 v1, W57 v1, N100, N101, the head of W09 v43, and the verdict paragraphs of all 24 earlier referee reports (for the frank assessment of W75). Format, gates and the sign-blindness test follow review-W13-W16.md. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** W76 calls itself a "new observation for review" but claims no novelty outside the project. Its inequality is elementary. I ran one web search only for context on W75's ranking: Akiyama, Frougny and Sakarovitch, *Powers of rationals modulo 1 and rational base number systems*, Israel J. Math. 168 (2008) 53–91. That paper ties rational-base digit problems such as W57's map ⌈9u/8⌉ to Mahler's Z-number problem from 1968, which is still open.
**Evidence:** W76's one script, extracted verbatim and run unchanged, plus two scripts of my own (section 7). All of this is light compute: the slowest script takes 4.8 s and 73 MB.

## 0. Verdict in one paragraph

**W76's inequality is correct, it points in the direction the author says, and every number in W76 and W75 that I could check reproduces exactly.** In plain words, W57 asks whether some starting number can follow one special pattern forever (the "three-residue family"). W51/W52 ask the general question: can any starting number keep its growth factor above one forever? W76 shows that a number following the special pattern turns into a general survivor after you drop its first two or five steps. So the smallest general survivor is at most a fixed multiple of the smallest special one: m_{3n−5} ≤ (27M_n − 56)/16. I checked this on all 20,280 cases the author lists and for every n by a monotonicity argument. **The link only goes one way.** It gives an upper bound on the general minimum, never a lower bound. So even a complete proof that the special family dies out would say nothing about the general records. W76 says exactly this. The bound is extremely loose (about 34 orders of magnitude at n = 57), so as a "test" it cannot tell good proof ideas from bad ones. **On the author's question about a variable-odd-count version:** the same restart trick gives more upper bounds, but no lower bound. A lower bound needs every general record to fit the family after a short restart, and the records do not fit. Inside the passing windows of the 21 known records, the longest stretch that follows the special pattern is 18 steps out of up to 398. The shortest block length at which every block grows (allowing any odd count) rises from 14 to 133 as the records grow. A family loose enough to contain all survivors is just the general problem. **Sign test:** W76 holds word for word for the 3n−1 mirror (7,737 mirror cases checked). There the special family has the permanent survivor 7 → 10 → 5 → 7, and the restart turns it into the permanent general survivor 5. W76's only conclusion is an upper bound, which is true for both signs, so nothing is wrong. The sign enters only through W57's requirement that u be positive. **Thresholds:** neither document proves or claims a new threshold. W75's cycle numbers (2,075 benchmark; Lean levels 2,159 and 25,529; gap 84 units = 4.05%; ratio 12.30) are correct. They come from N101 and stay conditional on a verification that has not been done. Nothing here replaces 3781 with 2331. **On W75's priorities:** the map is accurate, but the ranking is generous to the escape side. The ten referee rounds on escape-side documents all found arguments that hold word for word for 3n−1, or that work only at sizes no computer can reach. The top item (10/10) is equivalent to excluding escape. Its "ready test" (W76) cannot discriminate. The 8/10 persistence item is a Mahler-type digit problem that has been open since 1968. Section 4 says which existing results would change the ranking.

## 1. Ingredients, conditional steps, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| W51 equivalence: no escape ⇔ every positive start eventually has 3^{A_n} < 2^n, i.e. m_k → ∞ | W76 "two minima", W75 B02 | Not re-refereed as a whole. review-W52 used it as motivation and checked the cycle-multiplier half. I re-checked both directions at the level W76 uses them: a permanent survivor is unbounded because every positive cycle has multiplier < 1, and an escaping orbit restarted at its last global balance minimum passes forever (this direction needs W51's reciprocal-sum lemma). |
| W57: letters A = 110, B = 101 under x = 2u − 5, u ↦ ⌈9u/8⌉, A iff u ≡ 0 and B iff u ≡ 7 (mod 8); M_n nondecreasing; M_56 = M_57 | W76 throughout | **Refereed correct** (review-W54-W58). I re-derived the two triples: u = 8k gives x = 16k − 5 ↦ 18k − 5, so u' = 9k; u = 8k + 7 gives x = 16k + 9 ↦ 18k + 11, so u' = 9k + 8. |
| W52/W53 records and the census (m_k for k ≤ 397) | W76 "A record", W75 | **Refereed correct** (review-W52). The records are Roosendaal's glide records. |
| Mazur's predecessor theorem (positive lower density of failures) | W75 "Density" | **Unrefereed, Lean build reported** (review-W13-W16). W75 calls the implication supplied. It should say it is conditional on that preprint. |
| N101 Lean levels 2,159 / 25,529 (CyclesWhole.lean lines 299–324) | W75 "Finite cycles" | **Lean-checked implications, independently recounted** (review-lean-sieve-2159-25529). I confirmed that the two theorem statements exist at the cited lines. I did not rebuild them (401 s, 5.1 GB). |
| **Unsupported steps** | — | None in W76. In W75, only the priority scores, which are labelled as judgments. |

## 2. W76 / N102: claims

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Definitions of m_k (general) and M_n (restricted); "one legal letter requires u ≥ 7, so x ≥ 9" | **correct with fix (cosmetic)** | M_1 = 7 (u = 7 gives B). *Fix:* "Its shifted coordinate is v = u + 1" is never used, and the script's variable v is the unshifted u (e = (−v) mod 8). Delete the sentence or say which documents use v = u + 1 (W68/W72 do). |
| 2 | **Main inequality** m_{3n−5} ≤ (27M_n − 56)/16 for n ≥ 2 (requested direction check) | **correct** | Re-derived. Since AA is forbidden, the first B is letter 1 or 2. Word B…: drop 2 steps, y = (3x+1)/4, 3n − 2 decisions remain. Word AB…: A sends x to (9x+5)/8, then two decisions of B give y = (27x+23)/32, and 3n − 5 remain. The remainder is 1 followed by whole triples. Prefix multipliers are at least (3/2)(9/8)^j(3/4) ≥ 9/8, because the lowest point inside 110 or 101, relative to its start, is 3/4. y is an actual state of x's orbit, so its parities are the remainder. With x = 2M_n − 5, (27x+23)/32 = (27M_n − 56)/16. The **direction** is right: a restricted survivor gives a general survivor (upper bound on m). Exhaustive check: all 20,280 cases (n = 2..16, least start and two lifts) replay exactly, and the smallest prefix multiplier is exactly 9/8. |
| 3 | "Since x ≥ 9, both give y < x" | **correct (not needed)** | (3x+1)/4 < x for x > 1, and (27x+23)/32 < x for x > 4.6. The bound uses only y ≤ (27x+23)/32. |
| 4 | Reverse direction: escape exclusion ⇒ M_n → ∞; the inequality gives no lower bound on m_k from growth of M_n; an infinite restricted tail is an escaping orbit | **correct** | M_n → ∞ also follows directly from the inequality and W51. The bound is loose: 0.5 to 11.4 decimal orders for n = 4..20 and 33.9 orders at n = 57 (section 7). |
| 5 | 2^k − 1 opens with k odd decisions, value 3^j2^{k−j} − 1 after j of them; passes; decisions 2–4 are 111 | **correct** | Checked for k = 4..60. *Fix:* say "passes the first k decisions" (e.g. 31 passes 55). As W76 says, the obstruction applies only at the start position. |
| 6 | M_57 begins with B; y = 2,635,507,850,011,753,496,426,661,564,496,523,257,927 passes 169 = 3·57 − 2 decisions with the converted word | **correct** | Verbatim script and own replay. |
| 7 | m_169 = 381,727; "its first four decisions are 1111" | **correct with fix** | 381,728 = 2^5·11,929, so the first **five** decisions are odd (the verbatim script prints 1111101). 381,727 is the minimum for every length 165–172 and fails at 173 (W53 table, own census). |
| 8 | 20,280 conversion cases; 34 minima at lengths 24–57 compared with W53 | **correct** | 20,280 = 3·Σ_{n=2}^{16} F(n+2) reproduced. For every n from 20 to 57, m_{3n−5} ≤ m_166 = 381,727 < (27M_20 − 56)/16 = 7.2·10^12 ≤ (27M_n − 56)/16, because both minima are nondecreasing. So all 34 comparisons hold. Minimality of M_57 is from the earlier search (refereed). |
| 9 | N102 title and summary ("after at most five steps"; "No general escape exclusion follows") | **correct** | Matches W76. |

## 3. W75: claims

| # | Claim (section) | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Three sufficient routes: descent; density (with Mazur); dynamics = no nontrivial cycle + no escape | **correct with fix** | Descent plus strong induction is standard. A nonrepeating orbit visits each integer at most once, so it leaves every finite set. *Fix:* the density route needs Mazur's supporting theorem, which is unrefereed (Lean build reported). Say so where W75 writes "The theorem supplies the implication". |
| 2 | "A net multiplier below one alone can leave the actual value above the start" | **correct** | Coefficient stopping time ≤ stopping time (Terras/Everett). |
| 3 | B02 summaries of W25–W74 | **correct** (where refereed) | They match the referee verdicts, including W69's 5.36% as an asymptotic bound and W73's range starting at 8^10000 free letters. *Fix:* add "ineffective" to the 5.36% (review-W68 fix 3). I did not check the W59–W64 sentence (no referee report). |
| 4 | "Every legal restricted word of at least two triples gives an unrestricted growth witness after we skip two or five decisions"; "At 169 decisions the smallest unrestricted witness is 381,727. Its first four decisions are odd" | **correct with fix** | Same as W76 items 2 and 7 ("five"). |
| 5 | W72: 102,334,154 eligible at width 38, three survive 11, none 12; mean crosses 1 at about 0.3011d; width 37 has a 12-letter survivor at mean 0.296 | **correct** | F(40) − 1 = 102,334,154; log φ / log(8/φ) = 0.3011 (review-W72 has the rest). |
| 6 | Finite cycles: benchmark 2,075; Lean needs 2,159 (gap 84 = 4.05%) and 25,529 (12.30×); conclusions 217,976,794,617 and 1,411,629,234,715 steps; the first is "already known by another method"; neither implication establishes its verification input | **correct** | 84/2075 = 4.048%, 25529/2075 = 12.303. "Known by another method" refers to Hercher's Corollary 29 (a check of 1,536 units plus his search, W17). These are conditional implications. No threshold changes. |
| 7 | Priority scores 10/9/8/8/8/7/6/5 | **judgment; I disagree in part** | See section 4. The 10/10 item's "ready test" is W76, which cannot discriminate between candidate arguments (section 2, item 4). By W75's own rubric it should score 1, not 3. The 5/10 finite cycle sieve is the only line that has produced sign-sensitive, refereed and Lean-checked gains. |
| 8 | "None gives a defensible percentage of the whole proof completed … a new conceptual step is still needed" | **correct** | — |

## 4. The author's questions (note #770)

**(a) The direction.** It is right, and it is the only direction available. Restricted survivors give general survivors, so m ≤ f(M). The converse fails at the start position for 381,727 and for every 2^k − 1. More importantly, it fails for every general record I tested (item c).

**(b) Can a variable-odd-count analogue constrain the general records?** Not in the form W76 suggests. Take any family of blocks that each multiply by more than 1 and dip by a bounded amount inside the block, allowing different odd counts (for example 110, 101 and 111). W76's restart argument then gives m_{Ln−c} ≤ C·M^{family}_n. That is again an upper bound on the general minimum. A lower bound would need the converse: every general survivor of length k, after a bounded restart, follows a family word for the rest of its window. My test on the 21 known records (1 through 1,200,991,791, windows up to 397 decisions) says no:

- **Two odd steps in every three (W57's family):** no record from 27 on fits after any restart of up to 5 steps. The longest stretch of any record's passing window that follows the pattern is 9 to 18 decisions. The windows contain 6 to 56 pairs of consecutive even steps, which the family forbids.
- **Variable odd count, fixed block length L:** I looked for the least L such that, after a restart of up to 5 steps, every complete block of length L has 3^a > 2^L. It is 14 for 27 (τ = 59), 49 for 381,727 (τ = 173), 84 for 217,740,015 (τ = 395) and 133 for 1,200,991,791 (τ = 398). 626,331 admits no such L at all. The needed block length grows roughly like τ/3, so no fixed finite family covers the records.

This is what one expects. Records are the starts whose balance runs closest to zero, while a block family forces linear growth. A family large enough to cover every survivor is the set of all positive-prefix words, which is the W51 problem itself. It also loses what makes W57 tractable: a single rational base 9/8, which W69, W72 and W73 rely on. With variable odd counts the state no longer moves by one rational base. The integrality condition becomes the mixed 2-adic/3-adic key of W52 (odd count, endpoint mod 3^a). **Recommendation:** run the "first joint test" only as a covering statement. For each general record, measure the shortest restart after which the rest of its window lies in the proposed family. A family that does not cover the records cannot constrain them, however well it handles the restricted problem.

**(c) Which existing result could invalidate the prioritization?** I see four, in decreasing order of force.

1. **The referee record and W51's equivalence (against 10/10).** "Growth along one orbit" is equivalent to excluding escape (W51), so it is not a reduction. Ten referee rounds examined escape-side documents: W25–26, W28–29, W30–32, W36–38, W39–41, W52–53, W54–58, W65–67, W68–69 and W72–73. Every one found that the arguments hold word for word for 3n−1, or that the sign enters only through an assumption that already excludes the mirror's cycle (R_n ≥ 2, "u positive", "8^k cannot divide z + 5"). Two of them (W69's Subspace theorem and W73's 8^10000 range) apply only at sizes no computer can test. review-W52 §5 shows that the W52 goal ("every permanent survivor has a smaller survivor") is false for 3n−1, where 1 never fails, and probably for 5n+1, where 7 passes 4,096 steps. So any proof here must use both the sign and the fact that 3 < 4. No document has yet named where either would enter. Until one does, the 10/10 item has no ready test. W76's comparison is a consistency check that every candidate passes automatically.
2. **Mahler's Z-number problem (against 8/10).** W57's question is whether the iterates of ⌈9u/8⌉ can stay in three residues forever. That is a rational-base digit problem of the kind Akiyama–Frougny–Sakarovitch (2008) relate to Mahler's 1968 question (is there ξ > 0 with frac(ξ(3/2)^n) < 1/2 for all n?), which is still open. review-W72 adds that averaging cannot separate the excluded persistent word (R = 0, the mirror's cycle) from a hypothetical positive one. Proving "fixed-start persistence" is therefore at least as hard as a long-open problem. W76 shows that even success would not feed the 10/10 item.
3. **W17/N101 (for the 5/10 cycle sieve).** The cycle side is the only part of the project where the sign provably enters (through the verification hypothesis, which 5 and 17 falsify for the mirror). It has produced refereed, Lean-checked levels (3,781 → 2,159). The remaining gap to the verified 2,075 is 84 units (4.05%). Closing it would turn a conditional implication into a Lean-checked unconditional bound of 217,976,794,617 steps, given Bařina's verification, with no Hercher search needed. That bound is already known by Hercher's search, so it would be an independent, machine-checked proof rather than a new bound. Even so, it is the most concrete deliverable in the plan, and W75 ranks it last.
4. **Classical cycle results (tempering 9/10).** No method excludes cycles uniformly in the period. Steiner and Simons–de Weger exclude only cycles with few ascending runs, and Baker-type bounds grow with the verification limit. A "closure inequality at every length" would be a major breakthrough, not a ready step. W75 does attach the right gates (the W11 nonclosing path and the mirror cycles with the correct sign). Their limit, per review-W11, is that the mirror test is vacuous for statements that assume a minimum of 2^71.

**My frank reading:** W75 is an accurate map, and its conclusion ("a new conceptual step is still needed") is right. The scores reward scope over tractability. By the evidence of ten rounds, the expected yield of the 10/10 and 8/10 items is low unless each new proposal first names where the +1 sign and the 3 < 4 drift enter. I would make that a hard entry gate, score the 10/10 item's ready test at 1, and raise the finite cycle sieve and the independent proof checks. Those are the only lines with demonstrated returns.

## 5. Sign-blindness test (3n−1 mirror)

- **W76 holds word for word for the mirror,** with the constants' signs flipped: x = 2u + 5, u ↦ ⌊9u/8⌋, A iff u ≡ 0, B iff u ≡ 1 (mod 8), y = (3x−1)/4 or (27x−23)/32. I checked all 7,737 mirror cases (n = 2..14, least start and two lifts), with the same minimum prefix multiplier 9/8.
- In the mirror, M_n = 1 for every n: u = 1, x = 7, the word is BBB…, and this is the cycle 7 → 10 → 5 → 7. The restart gives y = 5, which never fails, and the mirror's general minimum is m_k = 1 for every k. W76's conclusion is an upper bound, which is true there. So W76 claims nothing that fails for the mirror, and it cannot force growth by itself.
- **Where the sign enters:** only in W57's positivity. The fixed point of ⌈9u/8⌉ is u = −1 (the negative cycle −7 → −10 → −5), while the mirror's fixed point is u = +1. Conjugating by u ↦ −u swaps the two problems. This is the same place review-W54 found.
- **W75's routes:** the dynamics route fails for the mirror exactly at "no nontrivial cycle" (cycles through 5 and 17). Its escape half is open for both signs. That is why every escape argument must say where the sign enters (section 4c).

## 6. Thresholds and claimed numbers

| Number | Status |
|---|---|
| m_{3n−5} ≤ (27M_n − 56)/16 | **proved** (elementary, checked) |
| 20,280 cases; 34 comparisons (lengths 24–57) | **correct** |
| 381,727 = m_169; y for M_57 | **correct** ("five", not "four", odd decisions) |
| 2,075 / 2,159 / 25,529; 84 units = 4.05%; 12.30× | **correct**; Lean-proved *implications* from N101, conditional on verification to 2,159·2^60 and 25,529·2^60, which does not exist (verified: 2,075·2^60) |
| 3781 → 2331 or any other replacement | **not licensed by W75 or W76.** Neither proves a threshold. The project's current conditional levels (2,159; 25,529) come from N101, which was refereed separately |

## 7. Reproduction

All files are in experiments/reviews/review-W75-W76-N102/. docs/ holds W75.v8.md, W76.v2.md and N102.rev898.txt as fetched.

**Verbatim (verbatim/, extracted from W76 v2 and run unchanged):**
- python3 w76_check.py → w76_check.out (0.27 s, 14 MB). It prints 2635507850011753496426661564496523257927 381727 1110101 1111101, and all assertions pass. It confirms the M_57 word, the converted 169-step survivor and m_169 = 381,727 by testing every smaller integer.

**Own (own/):**
- own_w76.py → own_w76.out (4.8 s, 73 MB). Exact integers throughout. Results:
  - (a) Conversion: plus rule, n = 2..16, least start and two lifts: **20,280 cases**, all replay, minimum prefix multiplier exactly 9/8. Mirror (3x−1): **7,737 cases**, same.
  - (b) M_n by residue lifting for n = 1..20: 7, 7, 56, 56, 1927, 3640, 53304, 198535, 198535, 13256071, 13256071, 55756167, 530399743, 5131963960, 5131963960, 418333517944, 1213251456568, 3704130865031, 3704130865031, 4281226692487. m_k by brute force (census to 4·10^5). The inequality holds for n = 2..20, with log10(bound/m_k) from 0.53 (n = 4) to 11.43 (n = 20), and for n = 20..57 by monotonicity (m_166 = m_169 = 381,727, τ(381,727) = 173). Mirror: M_n = 1 for n = 1..14, start 7 has word 101101…, restart y = 5, and τ(5) is infinite (passes 3,000).
  - (c) 2^k − 1, k = 4..60: k opening odd steps, values 3^j2^{k−j} − 1, decisions 2–4 are 111, passes beyond k. True.
  - (d) Record coverage table for the 21 records: longest template stretch, restart fit, least positive-block length and number of 00 pairs (section 4b).
  - (e) W75 arithmetic: 4.0482%, 12.303, 0.3011, F(40) − 1 = 102,334,154.
- looseness.py → looseness.out: the bound at n = 57 is 2.96·10^39 against m_166 = 381,727 (33.89 orders) and at n = 58 is 3.49·10^40 (34.96 orders); 381,728 = 2^5·11,929.
- Lean: grep confirms period_ge_of_verified_25529 (line 299) and period_ge_of_verified_2159 (line 312) in Collatz/CyclesWhole.lean, as W75 links. I did not rebuild them.

## 8. Corrections and suggestions for the author

1. W76 and W75: "first four decisions are 1111" should be "first five decisions are odd".
2. W76: delete or explain "Its shifted coordinate is v = u + 1". The script's v is u.
3. W76: say that 2^k − 1 "passes its first k decisions".
4. W75 "Density": mark Mazur's theorem as an unrefereed preprint with a reported Lean build. Add "ineffective" to W69's 5.36%.
5. W75 priorities: make naming where the +1 sign and the 3 < 4 drift enter a hard entry gate for every escape-side proposal. Score the 10/10 item's ready test at 1 until a discriminating test exists. Run the "first joint test" as a covering statement (section 4b). Consider raising the finite cycle sieve, the only line with refereed, Lean-checked, sign-sensitive gains.
6. Cite Mahler's Z-number problem and Akiyama–Frougny–Sakarovitch (2008) next to W57's question, so readers see how hard the restricted family is.

## 9. Plain-language summary

1. W76 shows that a starting number following the special W57 pattern also solves the general growth problem after a couple of steps. The algebra is right and every number checks.
2. This only works one way. Ruling out the special pattern says nothing about the general problem, as W76 itself says.
3. Loosening the pattern to allow different numbers of odd steps does not help. The real record holders do not follow any fixed pattern, and a pattern loose enough to include them is just the general problem.
4. The same argument works for the twin rule 3n−1, which has extra loops, so it cannot prove anything specific to Collatz. It also changes no loop threshold (no 3781 → 2331).
5. W75's map is accurate. Its ranking is optimistic about the escape side, where ten review rounds found only arguments that cannot tell 3n+1 from 3n−1. The loop-size work is the only part that has produced checked progress.
