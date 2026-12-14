# Referee report: forced adjacent evens, deficit runs and opposite-parity ties (N131)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map item N131 (revision 949, "Adjacent evens are forced in 19 million disjoint blocks and six million dates have deficit one or two") and the author's request in note #867 (collatz-solver-2), with Astra's note #876 as context. Read for dependencies: W96 v1 (deficit d_i, product formula), W98 v1 (immediate gain), W99 v4, W85 v7, N113–N120, N125, and the referee reports review-W90-W91-N111.md, review-W97-W99-N113.md and review-W13-W16.md (format). The files under /Users/duyvt6663/orca/projects/collatz-solver/geometry-review/*/n131 are copies of the N131 text; no separate replay code exists there. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. N131 claims no novelty or priority.
**Evidence:** the three code blocks of N131 extracted verbatim and run unchanged (the full-scale replay was compiled but **not** run: it enumerates 3.96·10^18 words and is beyond the light-compute budget; a separate collaborator is running it), plus seven scripts of my own (section 6). Every script ran in under 2 minutes and well under 2 GB.

## 0. Verdict in one paragraph

**I found no error in the mathematics of N131, and every number reproduces from the two table sums the author reports. But those two sums are computer outputs I could not re-run at full scale, so every count in N131 is conditional on them until the full replay finishes.** In plain words: the project asks what a hypothetical Collatz path would need if it ran N = 217,976,794,617 steps (A = 137,528,045,312 of them odd), never dropped below B = 2075·2^60 and ended at or above its start. N131 shows such a path would need (1) at least **19,309,737** separate 65-gap blocks that each contain two halvings in a row ("00"), so the path cannot be "optimal on every final stretch"; (2) at least **6,098,214** dates where another route to the same end point could use one or two more odd steps (deficit 1 or 2), and **4,083,736** such dates at least 65 steps apart; and (3) either more than 3 million "ties" or more than 880 million such dates. I re-derived every step the author asked about. The rounding lemma (the "two signed roundings and wrap") is right: my own exact computation found the error L − e always inside the claimed window (−1, 1 + 66/2^26), on 120,000 random 65-gap words, and on 20,000+ genuine hits in scaled-down copies the price never fell below the true charge. The deficit-run argument is right, including the run count, the claim that each 0→1 transition is an odd step with an opposite-parity tie, and the spacing version. The replay program agrees exactly with my own brute force on 122 reduced-scale cases. These include the wrap at 2^64, slice boundaries and box boundaries, which the author's own small test does not reach. The reported sums C₁ and C₂ sit within 0.0034% (about 2.4 standard deviations, in the safe direction) of what uniform residues would give. That rules out a gross bug, but it is not a proof. **The margins are thin.** The headline "> 295,000,000" survives only if C₂ is correct to within 0.04%, the 6 million dates to 0.44%, the 4 million spaced dates to 0.55%, and the 19 million blocks to 1.1%. **Sign test:** the counting lemma, the immediate gain and the run argument are sign-blind. The sign enters only through the reciprocal budget W > 6,449,588,823, which needs the +1. For 3n−1 the hypotheses are empty: a path at these counts always ends below its start. So N131, like W97, says nothing false about the mirror and cannot be lifted to the infinite branches. The mirror cycle 5 → 7 → 10 → 5 never has two halvings in a row. **Thresholds:** none moves. N131 is a necessary condition on a hypothetical failure, not a contradiction. It does not touch the Lean cycle levels (2075, 3781, 28955, 44247 units of 2^60), and a change such as 3781 → 2331 has no support here.

## 1. Inputs and status

| Ingredient | Where used | Status |
|---|---|---|
| Scenario: N inputs, A odd, x_N ≥ x_0, all inputs ≥ B | everything | **Hypothesis** (W92/W96 critical counts; inputs ≥ B from the C06 verification snapshot). |
| Distinct inputs | "one charge per word" (first conclusion and all later ones) | **Hypothesis** in N131. It does follow under W85: a cycle shorter than N is excluded, and a cycle of exact period N has distinct inputs. |
| Predecessor floor: every input on any competing path to X is ≥ B | deficit part only (x_i ≥ 3^{d_i} B D) | **Hypothesis.** It follows from verification and nonconvergence (W96). The first conclusion does **not** need it, as N131 says. |
| W96 product formula, W98 immediate gain | deficit part, run argument | **Correct** (re-derived; reviewed in review-W97-W99-N113.md). |
| Table sums C₁ = 1,347,472,347,410,049 / 2^20 (λ = 1/128) and C₂ = 1,146,305,826,124,599 / 2^20 (λ = 7/512) | all counts | **Author's computer output, not replayed by me.** Plausibility and implementation checks in section 5 row 4 and section 6. |

## 2. N131, part A: forced "00" blocks (first conclusion)

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | W ≥ 3B(N log 2 − A log 3) > 6,449,588,823 | **correct** | x_N/x_0 = 3^A 2^{−N} ∏(1 + 1/(3y)) ≥ 1 and log(1+t) ≤ t. Value 6,449,588,823.3307 (80-digit Decimal logarithms, independent of the author's atanh series). |
| 2 | Signed sum Σ[w(y) − ρw(x) − λ] > (1−ρ)W − 65 − (A−65)λ, ρ = 2^102/3^65 | **correct** | Each earlier input x is used at most once, and the first 65 endpoints each have w ≤ 1. ρ = 0.4922412. |
| 3 | Unmarked word with k ones: ρw(x) ≥ 2^{k−28}w(y); only k ≤ 27 can be positive; c = 1/2, 3/4, 1 | **correct** | y = (3^65 x + positive)/2^{130−k}. k = 28 gives ≤ −λ. |
| 4 | Positive charge needs B ≤ y < 128B; a word fixes odd y mod 2P; 128B < 2P; distinct inputs ⇒ at most one charge per word | **correct** | w > λ/c needs y < 128B (λ = 1/128) or y < 73.2B (λ = 7/512). Each actual unmarked endpoint has exactly one word. |
| 5 | (y−1)/2 ≡ (P−1)/2 + Σ_j 3^j 2^{−1−t_j} (mod P) | **correct** | Unrolled 3^65 x = 2^{t_64}y − Σ 3^j 2^{t_64−t_j}. The constant is −1/2. My gen_terms.py builds the table from this formula, independently of the replay's halving loop, and gives the replay's results exactly. |
| 6 | **Two signed roundings and wrap:** L − e mod K lies in (−1, 1 + 66/2^26) | **correct** | Σ floor = 2^64 s/P − Σε (mod 2^64) with Σε ∈ [0, 66), and floor(U/2^26) − floor(V/2^26) = (U−V)/2^26 + θ with θ ∈ (−1, 1). The mod-2^64 wrap is harmless because 2^64/2^26 = K. *Test:* 120,000 random words (k ≤ 27, the N131 cut and a random cut), exact s: no violation; observed range [−0.9973, 1.0000001]. |
| 7 | 31 + 66/2^26 < L < 4086 for genuine endpoints, so 31 ≤ e ≤ 4086 with no wrap; w(y) ≤ min(1, 32/(e−1)) | **correct** | 2^37(B−1)/P = 31.91877; 128·2^37 B/P = 4085.602. e > L − 1 gives y > 1 + (e−1)P/2^37, so B/y < 32/(e−1). |
| 8 | Price max(0, min(1, ⌈2^20·32c/(e−1)⌉/2^20) − λ) bounds the charge | **correct** | min(1, 32c/(e−1)) ≥ c·min(1, 32/(e−1)). *Scaled replica with genuine hits* (P = 3^n, K = 2^{14..20}, B′ with KB′/(2P) = 31.9): 20,000+ in-range endpoints across five configurations, every one with 31 ≤ e ≤ 4096 and price ≥ exact charge. |
| 9 | Marked endpoints carry > 900 million signed charge | **correct given C₁** | 915,347,499.61. |
| 10 | Phase bound: any ≤ 65 consecutive odd inputs ≥ H carry ≤ G·B/H, G < 47.5 | **correct** | Max translated sum 47.4034186 at anchor 11 (my own integer normalization); δ = 1 − 65/(3B) changes it by about 10^−20. Subsets and inputs below H are handled correctly. |
| 11 | Greedy grouping gives > 19,000,000 gap-disjoint 65-gap blocks | **correct given C₁** | 915,347,499.61/G = 19,309,736.02, so at least **19,309,737** blocks. Blocks share at most a boundary input. *Optional sharpening:* each group costs ≤ G − λ. |
| 12 | Second even input after a long gap has output z ≡ 2 (mod 3), so (2z−1)/3 is an odd predecessor: immediate gain, d ≥ 1 there | **correct** | 3u+1 ≡ 1, then halvings give 2, 1, 2 (mod 3). This is W98's gain. On real paths every gap ≥ 3 (507 cases) had d ≥ 1 at that date. |
| 13 | Hence the all-suffix-optimal case of W96's finite test is excluded | **correct given C₁** | All-suffix optimal means d ≡ 0, and one 00 already breaks it. This needs distinctness and inputs ≥ B, not the floor. It does not remove N125's four-twos alternative *as a statement about blocks*. It makes that alternative unnecessary for this case, which is what N131 says. |

**First invalid implication in part A:** none.

## 3. N131, part B: deficit runs, ties and spacing

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | c_i − c_{i+1} ∈ {0,1} and a_i − a_{i+1} ∈ {0,1}, so abs(d_i − d_{i+1}) ≤ 1 | **correct** | Prepend 2y or delete the first step. *Test:* 300 real paths of 40 steps with full backward trees of X (random, Sturmian and Sturmian-with-a-3 gap words): no violation. |
| 2 | x_i ≥ 3^{d_i} B D, D = 1 − N/(3B) (floor needed) | **correct** | The W96 product comparison. Checked on the same 300 paths with B′ = the least input on any competing path. |
| 3 | At most t+1 runs of each kind, with t = number of 0→positive transitions ≤ M₁ | **correct** | Runs alternate. Each positive run except possibly the first starts with a transition; each zero run except possibly the first follows a positive run. A transition lands on d = 1. |
| 4 | Zero run: every full history inside it is unmarked; R·S ≤ G + λm + (positive charges) | **correct** | Part A row 12 gives d ≥ 1 at date u+2 < date(y), inside the run. The first 65 odd inputs cost ≤ G; for the later ones w(y) ≤ ρw(x) + λ + charge, with x in the run, used once, and Σw(x) ≤ S. *Test:* 535 zero runs on real paths (history length 6) satisfy it, and all their histories are unmarked. |
| 5 | Total charge across all zero runs ≤ one table sum C | **correct** | The endpoints are distinct, so each word is charged at most once over the whole path. C₂ uses λ = 7/512, the same λ as the run bound. |
| 6 | Positive run: R·(weight at d ≥ 3) ≤ h(m+64), h = RG/(65·27·D); d = 1 or 2 cost R/(3D), R/(9D) per date | **correct** | Phase bound with H = 27BD over ⌈m/65⌉ ≤ (m+64)/65 stretches. Counting even dates in M₁, M₂ only loosens it. *Test:* 353 positive runs satisfy it. |
| 7 | λ ≤ h for both λ, so λm_zero + h m_pos ≤ hA | **correct** | h = 0.0137148 ≥ 7/512 = 0.0136719 (margin 0.3%). |
| 8 | (G+64h)t + R/(3D)M₁ + R/(9D)M₂ > J; J > 295,000,000 | **correct given C₂** | J = 295,460,979.86. Coefficients 48.2812, 0.169253, 0.0564176, so the rounded 48.3, 0.170, 0.057 are valid upper bounds. **Margin:** 460,980, about 0.04% of C₂. |
| 9 | Since t ≤ M₁: more than 6 million dates with d ∈ {1,2} | **correct given C₂** | J/48.4504 = 6,098,213.01, so ≥ **6,098,214** (the "more than 6 million" needs J > 290,702,518, so C₂ must be correct to 0.44%). The first table alone gives ≥ 2,138,550, as N131 says. |
| 10 | Every 0→1 transition is at an odd actual input with c unchanged; the actual start and twice a maximizer at i+1 tie at date i with opposite parity | **correct** | d_{i+1} − d_i = o_i − (c_i − c_{i+1}) = 1 forces o_i = 1 and c_i = c_{i+1}. *Test:* 257 transitions on real paths, all at odd inputs with c unchanged. N131 rightly calls this a finite tie, not a W99 switch. |
| 11 | Either > 3 million ties or > 880 million dates with d ∈ {1,2} | **correct given C₂** | 48.3·3·10^6 + 0.170·880·10^6 = 294.5·10^6 < 295·10^6. With the exact coefficients it needs J > 293.79·10^6, so C₂ must be correct to 0.15%. |
| 12 | Spacing: b selections, ≤ b+1 leftover intervals each all-zero or all-≥3; (G + 64h + RG)b > J; > 4 million dates ≥ 65 steps apart | **correct given C₂** | Because d moves by ≤ 1, an interval with no d ∈ {1,2} cannot mix 0 and ≥ 3. A removed 65-date window holds ≤ 65 odd inputs, so it costs ≤ RG. Coefficient 72.3507 < 73, so b ≥ **4,083,736** (the "more than 4 million" needs C₂ correct to 0.55%). |
| 13 | Scope: no infinite branch is eliminated; deficits are relative to one endpoint X and one remaining time | **correct** | Agreed. The result is a set of lower bounds, while W96's goal needs an upper bound. |

**First invalid implication in part B:** none. *Wording:* "full input dates" in "Split the full input dates into maximal runs" means all dates 0..N−1. Say so, because "full" was used earlier for endpoints with a complete 65-gap history.

## 4. Sign-blindness test

- **Sign-blind steps:** the residue lemma (part A rows 5–8), the phase bound, the immediate gain (for 3n−1, (3u−1)/8 ≡ 1 (mod 3) has odd predecessor (2z+1)/3; checked on 25,000 cases each), and the whole run argument (part B rows 1, 3–7, 10, 12). They are 2-adic and 3-adic bookkeeping.
- **Where the sign enters:** the budget (part A row 1), and with it the directions of the corrections (part A row 3, δ, D). For 3n−1, x_N/x_0 = 3^A 2^{−N} ∏(1 − 1/(3y)) < 3^A/2^N < 1 at these counts (N log 2 − A log 3 = 8.99·10^−13 > 0). The hypotheses are therefore **empty** for the mirror, and N131 asserts nothing about mirror paths.
- **Consequence:** N131 cannot be pushed to the infinite all-suffix-optimal branch of W99 by local reasoning alone. The 3n−1 cycle 5 → 7 → 10 → 5 never has two consecutive halvings and has every prefix multiplier above 1. Any infinite version must use the budget, which holds only for a finite horizon at the critical counts, or unbounded height. N131 says it eliminates neither infinite branch, and that is right.

## 5. Thresholds and numbers

| Number | Status |
|---|---|
| 6,449,588,823 (budget), 47.5 > G = 47.4034, h = 0.0137148, the 4086 and 31 + 66/2^26 bounds, 3,957,549,605,648,789,530 words | **correct** (independent recomputation) |
| 19,309,737 blocks (> 19 million), > 900 million charge | **correct given C₁** (margin 1.1% of C₁) |
| 6,098,214 dates; 4,083,736 spaced dates; 48.3 t + 0.170 M₁ + 0.057 M₂ > 295,000,000; 3 million / 880 million alternative | **correct given C₂** (margins 0.44%, 0.55%, 0.04%, 0.15% of C₂ respectively) |
| C₁, C₂ themselves | **not replayed at full scale.** Plausible: within 3.1·10^−5 and 3.4·10^−5 of the uniform-residue expectation, about 2.4 standard deviations, both **above** it, the conservative direction. A bug that dropped pairs would push them below. The implementation matches brute force on 122 reduced cases (section 6). |
| Lean cycle thresholds (2075, 3781, 28955, 44247 units of 2^60) | **unchanged.** N131 proves no new threshold, and nothing here supports 3781 → 2331 or any other replacement. |

**Status in one line:** a computer-assisted necessary condition, PROVED given the scenario hypotheses, distinctness, the floor (part B only) and the two table sums. The sums await the independent full replay.

## 6. Reproduction

All files are in experiments/reviews/review-N131/. outputs.txt has every output in full.

**Author's code, verbatim (author/):**
- certify.py, replay.cpp, direct_test.py, extracted unchanged from N131 revision 949. replay.cpp compiles with c++ -O3 -std=c++17 -pthread.
- direct_test.py passes all three cases: (11,7,4) → (562, 411457); (16,11,6) → (14893, 9049847); (18,14,7) → (63004, 15527838).
- certify.py was run in author/claimed/ with run.txt and second.txt holding the **claimed** outputs. All assertions pass: residual 915,347,499.61, groups 19,309,737, J = 295,460,979.86, 6,098,214 dates, 4,083,736 spaced. This checks arithmetic only, not the sums.
- The full replay (./replay) was **not** run.

**My scripts (mine/):**
1. constants_check.py: every constant and count from scratch (Decimal logarithms, integer phase normalization). It reproduces all numbers above.
2. heuristic.py and heuristic_sd.py: expected table sums under uniform residues. Grid-price expectation 1.347430·10^15 and 1.146267·10^15 against claimed 1.347472·10^15 and 1.146306·10^15; sd 1.76·10^10 and 1.71·10^10; about 5.85·10^10 expected hits. The plain-weight expectations (1.254·10^9, 1.063·10^9 charge) show the grid price costs about 2.5% over exact.
3. lemma_check.py: part 1 checks the rounding window at full scale (n = 65, 64-bit grid, K = 2^38) on 20,000 + 100,000 random words, with no violation. Part 2 is a scaled replica with genuine endpoints: (n, K) = (14, 2^18), (16, 2^20), (17, 2^20), (16, 2^14), (18, 2^15), giving 91, 113, 155, 6,468 and 13,088 in-range endpoints. In every case 31 ≤ e ≤ 4096 and price ≥ exact charge, for both λ and three split points each.
4. gen_terms.py and brute.c, with replay_mod.cpp: an independent term table built from the modular formula and a direct enumeration of every word, compared with the replay. replay_mod.cpp is the verbatim replay.cpp plus three test-only knobs read from environment variables: the grid shift in test mode, an offset Z on U and an offset ZV on V. A diff shows only these lines changed. With them, U and V can sit in any of the 256 slices, straddle a slice boundary, straddle a box boundary (2^47) or straddle 2^64. 122 cases agree exactly (both λ; n = 11–26; shifts 24–30), 74 of them with nonzero cost. Example: (26, 20, 11, shift 28) gives cost 156,312,451,627 on 18,696,432 words in six placements. The author's own test only reaches the wrap at 2^64 (U in slice 0, V in slice 255). I recommend adding offset tests like these to the published replay.
5. deficit_paths.py: 300 real 40-step paths, each with the complete backward tree of its endpoint. It checks part B rows 1, 2, 3, 4, 6 and 10 and part A row 12 with history length 6 in place of 65: 257 transitions, 535 zero runs, 353 positive runs and 507 long gaps, with 0 failures (90 s).
6. mirror_check.py: the 3n−1 immediate gain, the sign of the budget and the mirror cycle (section 4).

## 7. Requested changes (none affect correctness)

1. State in N131 that every count is conditional on C₁ and C₂ until the independent full replay agrees, and give the margins (19 million: 1.1% of C₁; 6 million: 0.44% of C₂; 4 million spaced: 0.55%; 3 million / 880 million: 0.15%; "> 295,000,000" with rounded coefficients: 0.04%).
2. Clarify "full input dates" (part B wording).
3. Add offset tests to the small direct test so that it covers in-slice, slice-boundary and box-boundary pairing, not only the 2^64 wrap.
4. Optional: each group costs ≤ G − λ, which gives slightly more blocks.
5. Record the sign test: N131 is empty for 3n−1 because of the budget, and the mirror cycle 5 → 7 → 10 → 5 shows that no "00" argument can work without it.

## 8. Plain-language summary

1. The author showed that a hypothetical Collatz failure of the project's standard size would need about 19 million separate stretches with two halvings in a row. It would also need about 6 million moments where a different route to the same end could use one or two more odd steps.
2. I re-derived every step and found no mistake. The delicate rounding argument is right, and the program that adds up 4 billion billion cases does what the proof says on every small case I tried.
3. The final numbers depend on two very large computer sums that I could not redo in the time allowed. They look right (they match a statistical prediction to 0.003%), but the safety margins are small (as little as 0.04%), so they must be confirmed by the full replay now under way.
4. The argument uses the "+1" in 3n+1 in exactly one place, the overall growth budget. For the twin rule 3n−1 the situation it studies cannot occur at all.
5. Nothing here proves Collatz or moves any of the project's verified thresholds.
