# Referee report: first mergers at deficit two (N136) and their common state (N137)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map items N136 (revision 968, "Two patterns characterize first mergers at deficit two, with witnesses 5 or 7 above the winner", parent N134) and N137 (revision 968, "All deficit-two rivals first meeting on one date agree at least nine steps earlier", parent N136), and the author's requests in notes #898 and #899 (collatz-solver-2 session). Read for dependencies: N134 (revision 968) and its referee report review-N134.md, which this report relies on for the replacement criterion, the extension lemma, the 100 obstruction and the "two zeros force divisibility by three" fact; W99 (equal-time merger classes) through that report. review-W13-W16.md was used for format. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. Neither item claims novelty. Both are elementary 2-adic/3-adic bookkeeping on parity words.
**Evidence:** the four code blocks of N136 and N137, extracted verbatim and run unchanged, plus four scripts of my own (section 6). Every script runs in under 9 s and under 130 MB.

## 0. Verdict in one paragraph

**N136 and N137 are correct. I found no invalid step, and every number checks out. Two sentences need a missing step written out, and one example deserves a remark about what it is. Both are true finite statements about integers. They are sign-blind (the 3n−1 mirror satisfies the mirrored statements word for word) and they move no threshold.** In plain words: take a path y that has the most odd (×3) steps possible at every stage on its way to some end point. Call another path a *rival* if it starts level with y, falls exactly two odd steps behind at its worst, and then joins y for the first time at some date r. N136 says such a rival exists exactly when y's last few odd/even steps before r read 001010 1…1 01 or 0101010 1…1 01. The explicit rival starts 7 or 5 above y where that pattern begins. N137 adds that all such rivals for the same r have already joined each other at least nine steps before r. The three things the author asked about hold. **(1) The 54-state certificate** is correct: its rules are the exact inverse of the offset recurrence. It closes with 54 states, and its only "bad" exits are the unit replacements of N134 (offset 1, deficit two never reached). My own search, written separately and with no cap on the offsets, reaches the same conclusion in 36 states. **(2) The use of N134 for the last excursion** is correct. A one-step-deep last excursion would have to start at date 0 or 1, which leaves no room for an earlier drop to two. The N134 hypothesis needs one line that N136 leaves out (section 2, row 3). **(3) The 3^21 lift** is correct. The depth-40 inverse tree of 2 + 3^21 t has the same shape and the same maxima for t = 0, 1, 2, 12345 and 10^30+7. The eight starts keep their deficits, and the list of eight is in fact **complete**. For N137 the rejection chains, the two boundary states (y_t+5 and 3y_t+16) and the sharp example (519 at date 0 and 7 at date 30 both reach 11 at date 31) all check out, both by hand and by brute force. **Most serious caveat (meaning, not correctness):** the 517-spread example is built on the trivial cycle 2, 1, 2, 1, …. Its parity word (01)^∞ has the "four length-two gaps" pattern at every other date, so a bounded Collatz orbit has infinitely many deficit-two mergers. The four-gap condition therefore cannot, by itself, tell an escape from a cycle. N136 says honestly that nothing here forces the pattern on an escape. **Thresholds:** none proposed. The Lean levels (2075, 3781, 28955 and 44247 units of 2^60) are unchanged, and **3781 → 2331 has no support here**.

## 1. Inputs and status

| Ingredient | Where used | Status |
|---|---|---|
| Deficit rule d' = d + a − b; y follows the bits b because it wins at every date (W100) | everywhere | **Correct** (review-W100-W104-N122.md, review-N134.md). |
| Offset recurrence: z = x − 3^d y, d' = d+a−b, 2z' = 3^a z + a − 3^{d'} b; the parity of x is b + z (mod 2) | N136 witnesses, certificate, N137 tables | **Correct**, re-derived: (3^a x + a)/2 − 3^{d+a−b}(3^b y + b)/2 = (3^a z + a − 3^{d'} b)/2. Backward: e = (2z + 3^d b − a)/3^a, h = d + b − a. The parity condition on e holds automatically (e ≡ a + b mod 2), so the certificate rightly omits it. |
| At positive deficit, z ≢ 0 (mod 3) | certificate, N137 | **Correct.** z ≡ x (mod 3) when d ≥ 1. A positive deficit needs an earlier odd step on x, and after an odd step x is never again divisible by 3, because the only predecessor of a multiple of 3 is its double. |
| No 100 in b; no 000 1^j 01 in b (N134); after two zero bits every winner is ≡ 0 (mod 3) | certificate, N137 | **Correct** (review-N134.md, section 2 rows 3–5; section 3 row 3). |
| N134 replacement criterion and extension lemma | last-excursion step | **Correct** (review-N134.md). See section 2, row 3 for how the hypothesis transfers to a rival that starts after date 0. |
| W99 equal-time merger classes | the escaping corollary only | **Correct but conditional on an escape.** The corollary says nothing if no orbit escapes. |
| N131, a verification floor, W85 | — | **Not used.** I confirm both items' independence claims. |

## 2. N136: the characterization

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Sufficiency: y_t+7 follows 110100 1^k 00 against 001010 1^k 01, and y_t+5 follows 1110100 1^k 00 against 0101010 1^k 01. The offsets are 7,11,17,7,11,4,2 and 5,8,11,17,7,11,4,2, then (1,2) held by the ones, then (1,1) and (0,0). The rival starts tied, stays strictly behind and first meets y at r | **correct** | Recomputed by hand from the recurrence, with each rival bit forced by the parity rule. *Brute force (brute.py):* at every one of the 256 + 496 + 18 + 14 + 41 pattern dates in my runs, the witness is a winner at t, first meets y at r, and has maximum deficit exactly 2. |
| 2 | The last positive stretch [s,r] ends at r, with state (1,1) at r−1 and b_{r−1} = 1 | **correct** | x_{r−1} ≠ y_{r−1} with equal images, so one of them is odd. If x were the odd one, d_r ≥ 1. So x is even, y is odd, and x_{r−1} = 3y_{r−1} + 1. |
| 3 | If the last stretch stays at deficit one, N134 puts its start at date 0 or 1, which leaves no room for an earlier trip to two | **correct with fix** | Dates are on y's axis (y is defined back to date 0), so the extension lemma applies whenever s ≥ 2. Its hypothesis, "x_s ≢ 0 (mod 3) or x wins at s−1", must be checked for a rival that starts at i > 0, which N134 did not address. *Fix (one line):* an earlier trip to deficit two contains an odd step of x, so x_s ≢ 0 (mod 3). That trip also needs at least two steps from i ≥ 0, so s ≥ 2. The lemma then gives a contradiction. *Test:* brute.py asserts that the last excursion reaches 2 for all 1,792 deficit-two rivals I found (both signs). |
| 4 | Excluded words: no 100; 000 only as exactly 000 1^m with m = 2, then (2,5) → (2,10) → (2,20) → (2,40) or (1,13), never 0 | **correct** | Recomputed by hand. My uncapped search (precut.py) contains exactly this branch: (2,5), (2,10), (2,20), (2,40), (1,13). |
| 5 | **The 54-state certificate** closes, and its only exits without a target suffix are offset 1 with no visit to two | **correct** | Run unchanged: prints 54 {(1, 1, False), (1, 2, False)}. The tuples are (z, leading zeros, reached 2), so both exits are N134's unit replacement (with k ≥ 1 and k = 0). The search has no depth or offset cutoff and is finite because the targets are cut off. *Independent proof (precut.py):* different state encoding (no pattern recognizer), with every route expanded until it reaches the state A(11) after touching two. It closes in 36 states (largest offset 68). The only return is E(1) without two, and A(11) is reached through a single forced chain. Both signs give the same result. |
| 6 | The certificate's closure is meaningful | **correct, remark** | Without the target cutoff the reverse graph is **infinite**. Returns after touching two exist at every odd offset 5, 7, 9, 11, … (3,067 distinct offsets below 20,000 in graph.py). These are longer excursions that pass *through* the target suffix. This is harmless, since necessity only concerns the suffix, but it explains why the pruning is essential. N136 could say so in one sentence. |
| 7 | The first pattern occurs only at date 0 | **correct** | A preceding 1 makes 100; a preceding 0 makes 000101 = 000 1^1 01. |
| 8 | **"Iff" on real integer trees** | **correct** | *brute.py*, which lists every start at every date for every endpoint and horizon with a continuously winning path: 3n+1, X ≤ 512, N ≤ 30 (7,551 horizons, 492 rivals); X ≤ 64, N ≤ 40 (1,174 horizons, 1,216 rivals); 300 random X < 2^64, N ≤ 28 (4,256 horizons, 15 rivals). Necessity and sufficiency hold at every date with no failure. The author's own finite script (one reference path per endpoint, X ≤ 256, N ≤ 18) prints Counter({'necessary': 25, 'sufficient': 18}), with all assertions passing. |
| 9 | Escaping corollary: after the first odd step, infinitely many such merger dates ⇔ infinitely many runs 1 0 1 0 1 0 1 0 1 (four length-two gaps between odd steps) | **correct, conditional on an escape** | Zeros are isolated (no 100) and recur (no integer stays odd forever), so each such run is followed by 1^k 0 1 with k ≥ 1. Each merger date r fixes t (N137), so infinitely many runs give infinitely many r. N136 rightly adds that nothing forces the pattern. *Remark:* the trivial cycle (bits (01)^∞) realizes the pattern at every other date (section 4). |
| 10 | Depth-40 example: 2, 3, 7, 9, 39, 123, 219, 519 are initial winners for X = 2, N = 40 with deficits ≤ 2; spread 517 | **correct (and complete)** | The author's script passes unchanged. *lift.py* builds the whole tree (203,444 starts). **These eight are exactly** the date-0 winners with all deficits ≤ 2, not merely "at least eight". As (offset, maximum deficit, first meeting date) they are (0,0,0), (1,1,4), (5,2,10), (7,2,12), (37,2,22), (121,2,30), (217,2,34), (517,2,40). The reference path is the trivial cycle 2,1,2,1,…; see section 4. |
| 11 | **The 3^21 lift:** adding 3·2^40 t keeps every comparison; the endpoint becomes 2 + 3^21 t | **correct** | The argument holds. A path with at most 21 odd inverse steps is integral according to the endpoint mod 3^21 alone, (2v−1)/3 is automatically odd, and padding with doublings gives a start at the right date. *Test (lift.py):* for t = 1, 2, 12345 and 10^30+7 the tree has the same size (203,444), c_0 = 20, the lifted 2 wins at every date, the eight lifted starts have deficit sequences identical to t = 0, and the full near-winner list is unchanged. The "distinct slopes" remark (values at different dates differ for large t) is right: the coefficient of t at date j is 3^{a_j+1} 2^{40−j}. |

**First invalid implication:** none.

## 3. N137: the common state and sharpness

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Transition table for A(z), B(z) under a prepended winning bit (0 or 1) | **correct** | Each entry is the backward recurrence with h = d + b − a ∈ {0,1,2}, e.g. B(z) with bit 1 forces a = 1 (h = 3 is excluded), giving (2z+8)/3. |
| 2 | Forced reverse chain A(1) →0 A(2) →1^k A(2) →0 A(4) →1 B(11) →0 A(7) →1 B(17) →0 A(11), with k ≥ 1 | **correct** | Every rejected branch was rechecked by hand: B(5)→B(10)*; B(7)→B(14)*; B(22)*; B(10)→B(20)*→B(16)→B(32)*; B(34)*; B(14)→B(28)*. *graph.py / precut.py:* the useful states before A(11) are exactly A(1), A(2) (after a 0 and after a 1), A(4), B(11), A(7), B(17), with the listed edges only. Deleting the two edges out of A(11) leaves **no** reachable return after touching two. The rival bits read off the chain are 110100 1^k 00 and 1110100 1^k 00, matching N136. |
| 3 | From A(11)*: 0 gives only E(7); 1 gives B(25) (dead) or A(8); from A(8): 0 gives E(5) or A(16); 1 gives B(19), which enters the B(28)/B(40)/B(56)/B(80) loop with no exit | **correct** | All entries recomputed, including B(56) → B(40), B(112)* or A(37)*, and A(37)* → B(77) → B(154)*. |
| 4 | At date r−k−8 all rivals have the same value: y_t+7 at t for the first pattern; (3y_t+16)/2 at t+1 for the second (from y_t+5 or 3y_t+16) | **correct with a small addition** | Both values give (3y_t+16)/2, since y_t is even (b_t = 0). The addition: say explicitly that every rival has already started by t (i ≤ t). This holds because all states after E(7)/E(5)/A(16) on the chain have positive deficit, and a rival starts at deficit 0. brute.py asserts i ≤ t and a single common value for every (endpoint, horizon, r): 256 + 496 + 14 groups (3n+1) and 18 + 41 (3n−1), with no failure. Largest group: six rivals for X = 2, N = 40, r = 40 (519 at 0, 219 at 6, 123 at 10, 39 at 18, 9 at 28, 7 at 30), all equal to 11 at date 31. |
| 5 | Both boundary states occur; nine is sharp: 519 from date 0 is 22 at date 30, 7 from date 30 is 7, and both are 11 at date 31 and first meet y at 40 | **correct** | The author's script passes unchanged and prints Counter({(5, True): 31, (5, False): 21, 'sufficient': 16}) for the depth-40 path. Here (5, False) counts rivals that are 3y_t+16 at t. Agreement at r−9 and disagreement at r−10 show that nine cannot be raised. The 3y_t+16 case occurs 46 times (X ≤ 512, N ≤ 30) and 285 times (X ≤ 64, N ≤ 40), but only for X = 2 in my ranges, which is the trivial cycle again. |

**First invalid implication:** none.

## 4. Sign-blindness test

- **Both items are sign-blind.** For the map (3x+e)/2 the recurrence becomes 2z' = 3^a z + e(a − 3^{d'} b). Starting from z_{r−1} = e, the whole reverse graph maps to itself under z ↦ −z. The mod-3 facts (no 100, divisibility after 00, no multiple of 3 after an odd step) mirror with residues 1 and 2 swapped. graph.py and precut.py with e = −1 give the exact mirror: 36 states, the chain A(−1) … A(−11), returns E(−7) and E(−5)/A(−16). **For 3n−1 the statements read: witnesses y_t−7 and y_t−5, boundary states y_t−5 and 3y_t−16, the same parity words, and agreement at r−k−8.** brute.py minus confirms this on 7,537 + 1,257 + 3,965 horizons (69 rivals, including five rivals for one date at a random X near 7.4·10^18), with no failure.
- **Where the sign enters:** only in the direction of the offsets (+5, +7 and +16 against −5, −7 and −16), through z_{r−1} = e. Nothing in N136 or N137 uses the +1 in any other way.
- **What this means:** N136 and N137 state nothing about Collatz cycles, so there is no statement here that fails for the mirror. Their escaping corollary is not a route to a contradiction either. The **3n+1 trivial cycle** 2,1,2,1,… is a continuously winning path (lift.py, horizon 40), and its word (01)^∞ has the four-gap pattern at every other date. A bounded Collatz orbit therefore has infinitely many deficit-two merger dates. The 3n−1 cycle 5 → 7 → 10 (word (110)^∞, a continuous winner per review-N134.md) has none. The four-gap count separates neither cycles from escapes nor one sign from the other. Any use of N136 against an escape still has to bring in height or the reciprocal budget, as the earlier reports said.

## 5. Thresholds and numbers

| Number | Status |
|---|---|
| Suffixes 001010 1^k 01 / 0101010 1^k 01 (k ≥ 1); witnesses y_t+7, y_t+5 | **PROVED** (finite, unconditional), and checked by brute force. |
| 54 states, exits {(1,1,False), (1,2,False)} | **correct** (reproduced exactly; independent 36-state closure). |
| Offset chains 7,11,17,7,11,4,2 and 5,8,11,17,7,11,4,2 | **correct**. |
| Eight tied starts 2, 3, 7, 9, 39, 123, 219, 519 (X = 2, N = 40), spread 517 | **correct**, and the list is complete (exactly eight). |
| Lift to 2 + 3^21 t | **PROVED**; checked for t up to 10^30+7. |
| Common value at r−k−8; boundary states y_t+5 and 3y_t+16; nine sharp (519/7 → 11 at date 31) | **PROVED**, checked. |
| Escaping corollary (merger dates ⇔ four-gap runs) | **PROVED conditional on an escaping, continuously winning orbit** (W99). Says nothing otherwise, and the pattern is realized by the trivial cycle. |
| Lean cycle thresholds (2075, 3781, 28955, 44247 units of 2^60) | **unchanged.** Neither item proposes a threshold. Nothing here supports 3781 → 2331 or any other replacement. |

## 6. Reproduction

All files are in experiments/reviews/review-N136-N137/. outputs.txt holds the full output of one run of everything (about 34 s in total).

**Author's code, verbatim (author/):**
- n136_certificate.py: N136's first block. Prints 54 {(1, 1, False), (1, 2, False)}; the assertion passes.
- n136_lift40.py: N136's second block. Prints verified [2, 3, 7, 9, 39, 123, 219, 519].
- n136_finite.py: N136's third block. Prints Counter({'necessary': 25, 'sufficient': 18}); all assertions pass.
- n137_finite.py: N137's block. Prints Counter({'sufficient': 36, (5, True): 28, (7, True): 17}), then Counter({(5, True): 31, (5, False): 21, 'sufficient': 16}); the 519/7 assertions pass.

**My scripts (mine/):**
1. precut.py: uncapped reverse closure up to A(11) for both signs, with its own state encoding (deficit, offset, leading zeros, all-ones flag, reached-two flag) and no pattern recognizer. Closes in 36 states. The only return is the unit replacement (offset ±1), and A(±11) is reached exactly once. This is a second proof of N136's necessity and of N137's forced chain.
2. graph.py ZCAP: the same graph without the cutoff at A(11) (capped at |z| ≤ ZCAP). Prints the useful edges, the cut test (deleting A(11)'s exits leaves no return after two) and the fact that returns after two occur at every odd offset ≥ 5 when the excursion runs past the suffix.
3. brute.py plus|minus XMIN XMAX NMAX [random COUNT SEED]: forward integer brute force from the definitions. It checks every winner at every date, the iff of N136, the last-excursion lemma, N137's boundary states, i ≤ t and the common value at r−k−8, and sufficiency at every pattern date. Runs: plus 1–512 N ≤ 30; plus 3–512 N ≤ 30 (without the cycle endpoints the largest offset is 7, at X = 83); minus 1–512 N ≤ 30; plus/minus 1–64 N ≤ 40; plus/minus 300 random X < 2^64, N ≤ 28. All assertions pass.
4. lift.py: the full depth-40 tree of 2 + 3^21 t for five values of t. Checks the maxima, the continuous win of the lifted 2, the eight deficit sequences and the complete near-winner list.

## 7. Requested changes (none affect correctness)

1. N136, "Why a long competitor must leave one of these suffixes": add the line that transfers N134's extension hypothesis to a rival starting at i > 0. An earlier trip to two contains an odd step, so x_s ≢ 0 (mod 3) and s ≥ 2 on y's date axis.
2. N136, certificate paragraph: say that the closure is finite *because* branches stop at a completed target. Without that cutoff, returns after two exist at every odd offset ≥ 5 (longer excursions through the suffix).
3. N136, "Seven is far from a global bound": "at least eight" can be "exactly eight". Also say that the reference path is the trivial cycle 2,1,2,1,… and that the lift makes it non-periodic only over the 40 steps.
4. N137, "Where they must agree": state that every rival has started by date t, since the chain has positive deficit after E(7), E(5) or A(16).
5. Record the sign test. The statements mirror to y−7, y−5 and 3y−16 for 3n−1. The trivial 3n+1 cycle realizes the four-gap pattern infinitely often, so this route cannot separate escape from a cycle without height or the reciprocal budget.

## 8. Plain-language summary

1. Picture the path that collects the most ×3 steps at every stage. N136 asks when a competitor that starts level, falls two ×3 steps behind and then catches up can first join it at a given moment.
2. The answer is a short fingerprint in the leading path's recent odd/even pattern, and the competitor can always be taken to start just 5 or 7 above it. N137 adds that all such competitors have already merged with each other at least nine steps before they join the leader. Nine cannot be improved.
3. I re-derived every step, ran the author's code unchanged and wrote my own independent checks: a second exhaustive search and a brute force over about 26,000 end-point/length cases, including end points near 10^19. Everything held. Four sentences need small additions.
4. The same statements hold for the twin rule 3n−1 with the signs flipped. Collatz's own loop 1, 2, 1, 2, … shows the fingerprint over and over. So this result alone cannot rule out a runaway Collatz path.
5. Nothing here proves Collatz or changes any of the project's verified thresholds.
