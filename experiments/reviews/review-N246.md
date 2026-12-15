# Referee report: N246, one shift bit on overlapping windows of the fitted gap length (with W171, W172, W175)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map item N246 as current on 2026-12-15 (map revision 1099, created 2026-12-15T04:36Z; snapshot in `review-N246/N246_item_snapshot.txt`), W171 v1, W172 v2, W175 v2, and for context W173 v1, W174 v1 and items N239–N245. N241–N245 are the one-paragraph summaries of W169–W174. N239 (Dyck schedules) and N240 (first multiplier drop by step 301,993) are on a separate line and do not feed N246. The author's request is note #1202; notes #1199, #1200 and #1204 are known to me only through the summary in the referee brief. I did not open them. I wrote no map items, docs or notes.
**Evidence:** N246's script, extracted verbatim and run unchanged, plus six scripts of my own in `experiments/reviews/review-N246/` (section 6). All use exact integer or rational arithmetic and run in under 5 s each.

## 0. Verdict in one paragraph

**N246 is correct as stated, and I found no invalid step.** Section 2's partner choice does what it claims. When we slide the two gap windows forward, the correction can stall in only one case: the stop "11", which happens only when the shift r equals the number of trailing zero bits of v. Choosing the partner trip so that (E+1)/G stays at least B/100 away from 2^d removes exactly that case. The identities, the case split, the counts and the exponents (0.0025, 0.04, 0.0234, 0.0066 and the chain 0.2998 → 0.2973 → 0.2546 → 0.2129 → 0.0417) all re-derive exactly. My tests on real integer paths confirm them, and they also show that the stalling case really occurs. So the partner choice is needed, not decoration. **N246 and Astra's W175 do not contradict each other. They are about different objects.** N246's "one bit" repairs two specific windows per piece. These pieces come from a family chosen so that all their gap corrections already sit in one bin of width x^−0.03, after all but about an x^−0.21 share of the pieces has been thrown away. W175 counts **every** one of the 332 overlapping 44-step windows on one real path, with no selection. There the corrections of one odd count spread over tens of units: 28 constants are needed at count 28, and even the best after-the-fact one-bit labelling leaves 242 misses. The headline "one shift bit restores exact rounding" needs that scope stated. The large error is mostly a scale effect: in the "00" case the later correction is exactly half the earlier one. It is not an arithmetic obstruction. **The argument holds word for word for the 3n−1 mirror**, under the substitution E → −E. That is harmless here, because N246 claims nothing about cycles or descent, but it means N246 cannot feed such a claim on its own. **N246 proves no verification threshold and changes none** (2075, 3781, 28955 and 44247 stand). Its "sufficiently large x" first bites at x ≈ 10^1041.

## 1. Inputs and conditionality

| Ingredient | Where used | Status |
|---|---|---|
| Supply of ≥ x^0.3199 disjoint trips with peak > 4.505L at one level x ≤ L ≤ x^1.04, inside ≤ x^0.34 steps above x with distinct states | N246 §1 (taken as a **hypothesis**) | N246 states it as a hypothesis, so its theorem is self-contained. The derivation of the supply (W171 §2, W170 §2–3) was **not refereed here**. Its survived-drop branch imports the unverified exponent-three preprint, as N246 says. |
| Three-map fit of W171 | N246 §1, §4 | **Re-proved, not inherited.** N246 uses batch size B = ⌈x^0.0025⌉ in place of W171's 4log₂x+4. This gives a new family with new exponents (0.2998 for W171's 0.2989, and so on). Note #1202's phrase "retains W171's x^.04 disjoint fitted pieces" is loose. Correct with fix: "re-selects pieces with the same three-fit property". |
| Prior art | — | No novelty is claimed, so I did no search. The slide identity is W173 (2) specialised. |

## 2. N246 claim by claim

| # | Claim (section) | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | §2: (2L−1)/3 < u, w ≤ L and L/2 < v, z ≤ L; 1/2 ≤ G ≤ 2 | **correct** | A launch must be odd (a halving cannot cross L upwards). The last trip input is even. W ≤ x^0.34/(3x) gives G > (2/3)(1−o(1)). |
| 2 | §2: Q = E/G = v(e^W − 1) ≥ (B/2−2)/6, so E ≥ B/30 | **correct** | Exact, since e^W − 1 = ∏(1+1/(3y)) − 1 ≥ Σ 1/(3y), and each of the k ≥ B/2−2 intervening launches y ≤ L gives v/(3y) > 1/6. Then E ≥ (1/2)(B/2−2)/6 ≥ B/30 for B ≥ 20. Real pieces: Q − k/6 > 0 in every batch tested (minimum excess 0.57). |
| 3 | §2: Q increases by at least 1/6 between successive candidate partners | **correct (strict)** | Moving the partner one trip later multiplies e^W by at least (1+1/(3y)) for the old launch y ≤ L, so Q rises by at least v e^W/(3y) > 1/6. Smallest increment on real pieces: 0.205 (3n+1) and 0.185 (3n−1). |
| 4 | §2 (1): a partner with \|R − 2^d\| ≥ B/100 exists; there is one forbidden interval | **correct** (requested check) | d = v₂(v) is fixed by the first trip before the partner is chosen. In Q-space the forbidden set lies in one interval of length ≤ 2B/100 + 1.5, because 1/G ∈ [1/2, 3/2+o(1)] varies with the partner. That interval holds ≤ 0.12B + 13 candidates, which is fewer than the ≈ B/2 in the last half once B > 34 (x > 10^614 as written). |
| 5 | §3: S_t = 3^t G and E_t = (3/2)^t(E+1) − 1 for t ≤ r | **correct** | Follows from W173 (2) with (p, r) = (0, 1). Verified exactly on 29,765 real 3n+1 windows (`slide_cases.py`). |
| 6 | §3: the three stops, with "11" only at r = d (**single resonance**) | **correct** (requested check) | V_t = v/2^t is even exactly for t < d, so r ≤ d. Then "00" ⇔ r < d, while "11" and "10" occur only at r = d. "10" needs r ≥ 1 because w is odd. All of this was asserted on every window: no exceptions. |
| 7 | §3 "11": E_j − E_i = (3/2)^r G(R − 2^r)/2, at least B/400 under (1) | **correct** | Exact identity verified. **The resonance is real:** on random 64-bit paths, 48 windows had E ≥ 10 and E_j = E_i exactly. All have R = 1 = 2^0 (all-odd gap words, where e + 1 = q). Without (1), the "growing error" can be zero. |
| 8 | §3 "10": i = r−1, j = r+1, E_j = (3/4)E_i + 1/4 − S_i/2 | **correct** | The slides are 01 then 10, so the count returns to b+i. \|E_j − E_i\| = (E_i − 1)/4 + S_i/2 ≥ B/120 − 1/4 ≥ B/400 once B ≥ 43. Both terms have the same sign, so nothing cancels. |
| 9 | §3 "00": E_j = E_i/2 | **correct** | The difference is E_i/2 ≥ B/60, with no cancellation. |
| 10 | Common odd count b+i, j − i ∈ {1, 2}, r < n, r ≤ 0.04 log₂ x, both windows inside the piece and overlapping | **correct** | x ≤ V_r = v/2^r ≤ x^1.04/2^r. The last input of the second trip is even, so r ≤ n−1 and j ≤ n. Overlap needs only ℓ > 2. |
| 11 | §4 counting: 0.2973 → 0.0427 → 0.2546 → bins x^0.2129 → x^0.0417/log x ≥ x^0.04 | **correct** (requested check) | Every identity is asserted exactly in `exponents.py`. The trip-correction bound 2n/3 and the gap bound Lℓ/(3x) = O(x^0.0827) are right. Fixing r and the stop costs O(log x). |
| 12 | §4: the gap words are pairwise distinct | **correct** | Equal corrections would force 2^ℓ \| v₁ − v₂ with 0 < \|v₁ − v₂\| < L < 2^ℓ, because ℓ ≥ B/2 − 2. As written, this bites at about x > 10^1620. |
| 13 | §4: separate constants per shift reach error (3/2)^{r+1}x^−0.03 = O(x^−0.0066), so rounding is exact | **correct** (requested check) | E_i is affine in E with slope (3/2)^i. E_j is affine in E_i with slope 1/2, 3/2 or 3/4 and a common S_i. 0.04·log₂(3/2) = 0.0233985, so the exponent is −0.0066015. Rounding is exact once x > 10^72.3. |
| 14 | §4: any single constant misses by ≥ B/800 on one window of every pair | **correct** | Triangle inequality on \|E_j − E_i\| ≥ B/400. This exceeds half a unit only for x^0.0025 > 400, that is x > 10^1041. |
| 15 | §5: numerators 179/130 and 170/103 over 64; one constant 19/32 > 1/2; per shift 27/128 | **computation correct; correct with fix** | Reproduced exactly. *But these are not the windows §3's rule picks.* On W172's pieces the rule gives stop "11" at r = 0 (shifts 0 and 1) for the first piece and stop "10" at r = 1 (shifts 0 and 2) for the second, so §4 would put them in different classes (`w172_example_rule.py`). The text says "illustrate the distinction only". Say also that the example is not an instance of the rule. |
| 16 | Headline: "one shift bit restores exact rounding" | **correct with fix (scope)** | True only for the two rule-chosen windows per piece, on a family pre-binned to width x^−0.03 in the base gap correction. That binning keeps x^0.04 of ≫ x^0.2546 pieces. The bit says nothing about other windows of the same (ℓ, b+i), whether at other shifts or in unselected pieces. Put "on the selected pairs" in the title and in the first sentence. |
| 17 | "Error ≥ x^0.0025/800": a growing obstruction | **correct, limited meaning** | The size is fed in by the choice of B (E ≍ B). The mismatch is a scale effect: E_j = E_i/2 exactly in "00" and ≈ (3/4)E_i in "10". This is W174's endpoint-height caveat again. A fit that knows the phase (or rescales by the endpoint) removes it, as N246 itself says. |

**First invalid implication in N246:** none.

## 3. Reconciling N246 with W175 (Astra #1204)

| # | Claim | Verdict | Decisive test |
|---|---|---|---|
| 1 | W175: start 63,728,127, first descent at step 376 to 49,521,089, 332 windows of length 44 | **correct** | Reproduced. |
| 2 | W175: at most 52 hits and 280 misses with one optimal constant per count; count 27 has 81 windows and a best interval of 8 | **correct** | Reproduced with integer arithmetic. |
| 3 | W175: menus of 22 (count 27) and 28 (count 28) constants, so 5 bits are needed in that lookup model | **correct** | Greedy cover reproduced: {23:3, 24:3, 25:11, 26:17, 27:22, 28:28, 29:22, 30:17, 31:9, 32:6, 33:1, 34:3, 35:2}. |
| 4 | "One extra bit is insufficient" on that sample | **correct** | The best possible one-bit labelling, chosen after seeing the data (two constants per count, optimal by dynamic programming), gives 90 hits and **242 misses**. Two bits give 151 hits and 181 misses. |
| 5 | Does W175 refute N246? | **No: different objects** | N246 compares **two windows per selected piece**, at rule-fixed shifts, with every base correction already in one x^−0.03 bin, asymptotically, with gap length ≥ x^0.0025/2. W175 uses **all** windows of length 44 on one finite path, with no selection. On W175's path, N246's own pairing is visible: in 202 rule pairs the median \|E_j − E_i\| is 5.05, and 99% exceed half a unit. But the base corrections at count 27 range over 2.26…44.6, and at count 28 over 3.88…132.1. That is far wider than any bin, so the second ingredient of N246's repair (the binning) is missing there. W175's sentence "That does not cover the entire path" is right. |

## 4. Thresholds and numbers

- **No verification threshold is claimed in N246, W171, W172 or W175.** None of N13's thresholds (2075, 3781, 28955, 44247 in units of 2^60) and none of the Lean bounds F1–F6 in Collatz/Cycles.lean is affected. Nothing here could support a replacement such as 3781 → 2331.
- Every asymptotic statement in N246 is **proved as a limit statement**, with ineffective implied constants. As written it starts to bite at: x > 10^72 (rounding of the per-shift fits), x > 10^614 (a partner exists), x > 10^1041 (single-constant error above half a unit) and about x > 10^1620 (2^ℓ > L for the distinctness of gap words).
- The finite numbers (179, 130, 170, 103; 19/32; 27/128; the case tallies 410/386/1273 printed by N246's script; W175's 52/280, 8, 22 and 28) are **all correct**.

## 5. Sign-blindness test (3n−1 mirror)

**The argument holds word for word for 3n−1.** On positive integers, 3n−1 is 3n+1 conjugated by y → −y. In the mirror every correction is ≤ 0, and with E′ = −E each identity of §3 becomes the 3n+1 identity exactly: E′_t = (3/2)^t(E′+1) − 1, E′_j − E′_i = (E′_i + 1 − S_i)/2 in "11", E′_j = E′_i/2 in "00", and E′_j = (3/4)E′_i + 1/4 − S_i/2 in "10". I verified this on 42,099 mirror windows and on the mirror cycles through 5 and 17. The resonance also occurs in the mirror: 14,435 windows with \|E\| ≥ 10 and E_j = E_i, mostly on runs of odd steps. The partner choice uses \|E\| only.

**The sign enters only in second-order terms.** For 3n+1, e^W − 1 ≥ W helps. For 3n−1, 1 − e^{−\|W\|} ≤ \|W\| costs a factor 1 + o(1) in Q ≥ k/6 and in the 1/6 increment. The smallest mirror increment found was 0.185, still above 1/6. **Consequence:** N246 is a statement about how windows may be described, and it is true for both signs. It claims nothing about cycles or descent ("does not force descent"), so passing the test this way is not a defect. But N246 cannot rule out anything that the mirror's cycles through 1, 5 and 17 exhibit. Any future use of it towards descent must add an input that is false for 3n−1.

## 6. Reproduction (`experiments/reviews/review-N246/`)

| Script | What it does | Output |
|---|---|---|
| `n246_doc_script.py` | N246 §5 code, verbatim, run unchanged | `Two rows of numerators [[179, 130], [170, 103]]`; `Paired slide identities {'00': 410, '10': 386, '11': 1273}` (0.1 s) |
| `slide_cases.py` | §3 on every window (lengths 6, 12, 24, 40) of 189 paths per sign, plus the mirror cycles: r ≤ d, case ⇔ (r < d or r = d), all identities, resonance witnesses | 3n+1: 29,765 windows {00: 3096, 10: 2695, 11: 23974}, 48 exact resonances; 3n−1: 42,099 windows {00: 1921, 10: 1432, 11: 38746}, 14,435 resonances; cycle 17: 334 windows; cycle 5: 348 windows; "all identities hold" (3 s) |
| `partner_choice.py` | §2 on real trip–gap–trip batches (B = 6, 8, 12, many levels, 3000-bit starts, both signs): Q > k/6, increments > 1/6, forbidden count ≤ 6(2B/100+2)+1, stop types | 3n+1: min Q − k/6 = 0.57, min increment 0.205, forbidden 0 ≤ 13.7, 67 batches, no failures; 3n−1: min increment 0.185, 64 batches, no failures. *Observation:* real paths give at most 17 trips at one level, so N246's regime is purely hypothetical, as intended. |
| `w175_reconcile.py` | W175 recomputed independently, plus the best one- and two-bit repairs and N246-type pairs on the same path | descent at 376 → 49,521,089; hits 52 / misses 280; 1 bit: 90/242; 2 bits: 151/181; menus max 28; count 27 range 2.256..44.607, best 8; count 28 range 3.884..132.091; 202 rule pairs, median gap 5.05, 99% > 1/2 |
| `w172_example_rule.py` | Which shifts §3's rule picks on W172's two pieces | piece 1: stop 11, r = 0, shifts (0,1); piece 2: stop 10, r = 1, shifts (0,2): different classes |
| `exponents.py` | Exact decimal check of every exponent identity, and the x at which each bound bites | all identities hold; 0.04·log₂(3/2) = 0.0233985…; thresholds 10^72.3, 10^614, 10^1040.8, about 10^1620 |

Outputs are saved beside each script as `*.out`.

## 7. Corrections for the author

1. **Scope the headline.** "On the selected pairs, one bit separating the two rule-chosen shifts restores exact rounding." Say that the bit does not cover other windows of the same length and count. W175 shows that on all windows of a real path even one optimal bit leaves 242 of 332 misses.
2. **Note #1202 and §1:** say that the pieces are re-selected with B = ⌈x^0.0025⌉, not "retained" from W171.
3. **§5:** say that shifts (0, 2) are not the §3 rule's pairs for the first W172 piece, which is a "11" stop with shifts (0, 1), and that §4 would separate the two pieces.
4. **Interpretation:** add that the B/800 error is a scale effect (exactly 1/2 in "00"), the same caveat as W174. It is not an arithmetic incompatibility.
5. **Mirror:** add one line saying the argument is sign-blind (E → −E), so it cannot contribute to descent without a sign-sensitive input.

## 8. Plain-language summary

1. Over a stretch of a Collatz path, the next number is roughly a fixed multiple of the current one, plus a small "correction". The question was whether one correction per kind of stretch can predict the numbers exactly.
2. N246 shows that, on a carefully chosen collection of stretches, sliding the window by one or two steps changes the correction by a lot, so one correction cannot fit both positions. One extra bit (early or late position) fixes it. I checked every step, and the trick that stops the two corrections from accidentally matching works.
3. Astra's finding is about something else: every window along a real path, with nothing chosen. There one extra bit is far from enough. Both results are right.
4. The same reasoning works for the 3n−1 variant, which has extra cycles. So this result cannot by itself help show that 3n+1 always comes down, and the author does not claim it does.
5. No numerical verification threshold changes.
