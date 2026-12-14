# Referee report: the 3 mod 8 shortcut, the negative-cycle barrier and the switching counterexample (W54–W58; N90, N91)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W54 v2 ("A shortcut for the 27 family and a proof of its limits"), W55 v1 ("Checking the first meeting"), W56 v2 ("Why frequent switching does not force a shortcut"), W57 v1 ("The fixed starting integer • Three residues modulo 64"), W58 v1 ("Checks for the switching argument and the 56-letter minimum"), map items N90 and N91 (revision 883), and the author's requests in notes #743 (on N90) and #746 (on N91). Read for context: W47 v2, review-W52-W53-N89.md (the general meeting lemma), experiments/friends/growth-audit/REPORT.md (W47/W48 audit), and review-W13-W16.md for the format. I wrote no map items, docs or notes.
**Prior art:** none of the five documents claims novelty, so I ran no web search (section 1 gives context from the project's own record).
**Evidence:** the 14 scripts in W55 and W58, extracted verbatim and run unchanged, and 7 scripts of my own (section 8). All of this is light compute. Every script finishes in under 25 s and under 1 GB, except own_tail.py. That one makes five separate exact computations in 134 s and 156 MB.

## 0. Verdict in one paragraph

**I found no invalid step. Every claimed number reproduces exactly.** The first meeting for starts that are 3 mod 8 (equal odd counts) is at length 31: 431,420,699 meets 13,481,895 at 700,480,757. That holds even if the meeting may occur at any lift of the two residue classes, not only at the smallest representatives. My own enumeration finds no such meeting at lengths 3 to 30 and exactly one class at length 31. The counts 23,642,078 / 4,231,093 / 1 and the whole broader-test table match to the digit. **The negative-cycle barrier for pure repetitions of 110 is right (requested audit).** That includes the case b ≤ 2k (reverse the path onto the cycle through −5, where every magnitude is at least 5 and each pair of odd steps gives at most 9/8) and the truncation when b > 2k. In fact, for b ≤ 2k it bounds rivals of any length, not only shorter ones. **W56's theorem is right (requested audit).** The offset-four exclusion and the partial-prefix lifting both hold. One intermediate inequality is false as written: the rival's normalised sum is at least 1 − (4/9)^j, not 1 − 9^(−j). The conclusion C < 6 still follows, because 7(8/9)^j > (4/9)^j. An exhaustive inverse search found no shorter stronger path for any allowed word through 14 letters (all prefixes, two lifts), and the offset 4 never appears. In the control word from W54 the offset 4 appears just before the known shortcut. W57's reduction to the residues {7, 56, 63} mod 64 and M₅₆ = 1,757,005,233,341,168,997,617,774,376,331,015,505,287 are right. M₅₇ = M₅₆, and M₅₈ = 20,693,163,619,743,062,435,978,042,030,089,743,254,919 (new). **Limits:** W56 is a statement about parity words. It shows no integer that escapes, and it excludes only *shorter* rivals with a *larger* multiplier. The wider meeting lemma (review-W52 §3) still removes 46% of the integer starts that realise an allowed prefix: those that are 2, 4, 5 or 8 mod 9 have a smaller start running through them. **Sign test:** W54's barrier and W56's theorem hold word for word for the 3n−1 mirror (identical computational results). The sign enters only where a fixed positive integer is required. In W54 that is "8^k cannot divide z + 5". In W57 it is the fixed point u = −1 of ⌈9u/8⌉, which is the negative cycle −7 → −10 → −5 and satisfies the residue condition forever. **No cycle threshold is affected:** nothing here concerns cycles, no threshold is claimed, and 3781 stays (no 3781 → 2331).

## 1. Prior art, conditional steps, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| Coefficient stopping time τ, records, the equal-odd-count meeting lemma | W54 throughout | Refereed in review-W52-W53-N89 (correct; τ is Terras/Everett prior art; records are Roosendaal's glide records). |
| General meeting lemma (unequal odd counts, ρ ≥ 2^max(0,n−m)) | W54 "broader test" uses the special case b ≤ a, shorter, ρ > 1 | Correct as used. The full lemma also admits *longer* rivals with more odd steps, and starts whose path runs *through* z. W54 and W56 do not use these (section 5, item 13). |
| W47 window theorem (Subspace Theorem; refereed correct in the growth audit) | W56 "Why this defeats the switching argument" | Used only as the target that the random word must satisfy. W56 does not depend on it being true. |
| Symbolic countermodels to "switching forces X" | W56 | Same kind of observation as W50's symbolic warning, which the growth audit accepted. W56 is a new instance, aimed at shortcuts rather than descent. |
| The ⌈9u/8⌉ digit problem | W57 | A rational-base (9/8) numeration question of Mahler Z-number type. Andrieu–Eliahou–Vivion (cited in W47) place it in that setting. No novelty is claimed. |
| **Unsupported steps** | — | None among the proofs. The one false inequality (W56, rival sum) is not load-bearing (section 4, item 5). |

## 2. W54 / N90: claims

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | 431,420,699 reaches 700,480,757 in 31 steps; 13,481,895 reaches it in 26; both have 20 odd inputs and pass through arrival | **correct** | bridge.py replays both step by step with an assertion at every step. |
| 2 | The smaller start arrives with factor 2^5 and passes every length the larger passes; failures at 34 and 42 | **correct** | This is the W52 lemma (refereed). test_bridge asserts (34, 42). |
| 3 | Family z = 431420699 + 2^31 k, y = 13481895 + 2^26 k; endpoints shift by 3^20 k; z = 32y + 59; every z ≡ 3 mod 8 | **correct** | 32·13,481,895 + 59 = 431,420,699, and 32·2^26 = 2^31. Replayed at k = 0, 1, 2, 517, 2^99. |
| 4 | The old relation z + 1 = 2^d(y + 1) would need z = 32y + 31 | **correct** | Arithmetic. |
| 5 | 31 is the least length for an equal-count meeting in the 3 mod 8 family; two searches agree | **correct (stronger than shown)** | W55's forward counter tests only the smallest representatives (k = 0). The backward search gap.py tests all lifts. My own_meet.cpp notes that two passing words with the same odd count a and endpoints congruent mod 3^a always meet at *some* lift. Counting all such pairs gives 0 family words at lengths 3 to 30 and 1 at length 31 (z = 431,420,699, y = 13,481,895). At every length 3 to 31, the any-lift count equals W55's k = 0 count (e.g. 4,231,093 at length 31). |
| 6 | 23,642,078 passing words at length 31; 4,231,093 with a rival; exactly 1 in the 3 mod 8 family | **correct** | meet_equal 31 output is byte-identical to W55's table (10.7 s, 0.49 GB). |
| 7 | A smaller start that passes to the same endpoint with at least as large a multiplier survives forever whenever the larger does; 411/391 example (τ 15 against 7) | **correct** | After the meeting, P_y = ρ·P_z with ρ ≥ 1. test_meeting checks the example. As W54 says, it rules out only the least permanent survivor, not a finite record. |
| 8 | Length-21 broader counts: 3,256 of 8,468 (3 mod 8); 18,464 and 8,567 of 46,611 (all) | **correct** | meeting.py output equals W55's table. It also prints lengths 1 and 2, which the document omits, harmlessly. |
| 9 | 110 repeated k times: z = 8^k h − 5, X = 9^k h − 5, multiplier (9/8)^k, every prefix passes | **correct** | Each triple is (9z + 5)/8, so z + 5 scales by 9/8. Passing multipliers inside a triple are 3/2, 9/4, 9/8 times the entering value. test_bridge checks k ≤ 50. |
| 10 | **Barrier, b ≤ 2k** (requested): reverse onto −5; inverse steps integral; states negative with magnitude ≥ 5; multiplier = (5/u_start)·∏ 3u/(3u−1) ≤ (9/8)^k | **correct** | Every reversed difference is 2·(integer), so parities match the alternative path. Negative states stay negative, and {−1, …, −4} is closed, so magnitudes are at least 5. Odd magnitudes are 5 or at least 7, and after −5 the next input is −7, so each pair gives at most (15/14)(21/20) = 9/8. A lone input gives at most 15/14 < 9/8. *Strengthening:* the bound uses no length condition, so it limits rivals of **any** length with at most 2k odd steps. |
| 11 | **Barrier, b > 2k** (requested truncation): the final segment holding the last 2k odd inputs is shorter than 3k and would beat (9/8)^k | **correct** | The segment starts at an odd input of the rival and has at most m − (b − 2k) ≤ 3k − 2 steps, so its multiplier is ≥ 9^k/2^(3k−2) > (9/8)^k. That contradicts item 10, which needs neither positivity nor passing. own_shortcut.py: 936 prefixes (k ≤ 12, h ∈ {1, 2, 3, 7}, every prefix length), no shorter stronger path. |
| 12 | A longer repetition prevents an earlier shortcut; the pure word cannot persist at a fixed positive start (8^k ∣ z + 5) | **correct** | Append the common remainder to an earlier shortcut. **This is the only place the sign enters W54** (section 6). |
| 13 | A⁴B⁹A²B² from 829,140,193,501,179 (51 steps) and 414,570,096,750,591 (50 steps) meet at 6,140,741,986,689,212 with 34 odd inputs each; both pass; families mod 2^51 and 2^50 | **correct** | bridge.py. Here y = (z + 3)/2. The W58 search also finds a different rival (621,855,145,125,887; 49 steps, 33 odd). |
| 14 | N90 title "First shortcut at 31 steps for starts 3 modulo 8" | **correct with fix (wording)** | Say "first *equal-odd-count* meeting". Shorter rivals with fewer odd steps already exclude a 3 mod 8 class at length 9 (W55 broader table, total3 = 1), and the 3-adic witnesses of review-W52 act at once. |

## 3. W55: the two searches

| # | Claim | Verdict | Objection / test |
|---|---|---|---|
| 1 | Forward: group by (a, endpoint mod 3^a); the only shorter input is y = s + 2^m (X − Y)/3^a; check 0 < y < r | **correct** | This is a k = 0 certificate. It is enough here because the any-lift count is identical at every length (§2 item 5). |
| 2 | Broader search: b ≤ a, 2^(n−m) > 3^(a−b), so the rival lift 2^m 3^(a−b) < 2^n | **correct** | Arithmetic. |
| 3 | Signed 64-bit is safe to length 31 (endpoint < 3^n) | **correct** | x + 1 grows by at most 3/2 per step, so the endpoint is at most 3^n − 1. Products stay below about 2·10^14. |
| 4 | Backward carry: C = 2^(g0) Y − 2^(f0) X, 3C′ = 2^(1+g+f) C + 2^(f0+f) − 2^(g0+g); group caps H[j] = ⌊log₂3^j⌋ − j; opening 110 forced; equal final groups skipped | **correct** | Re-derived. Group caps are exactly the passing test before each odd step. Skipping a common final group leaves an earlier meeting at a smaller length, which the loop has already tested. Each found pair is reconstructed and replayed. |
| 5 | Tables (forward 3 to 31 plus witness line; broader 3 to 21) | **correct** | Byte-identical (diff empty). The test suite runs 10 tests, OK, in 3.1 s. gap.py prints None for 3 to 30 and the witness at 31 (2.1 s). |

## 4. W56 / N91: claims

| # | Claim | Verdict | Objection / test |
|---|---|---|---|
| 1 | Every prefix of AAAB + (no AA) passes; lowest relative value is 3/4 inside B; (3/4)λ³ > 1 | **correct** | λ³ = 1.4238 and 0.75·1.4238 = 1.068. Every B comes after AAA. |
| 2 | Rival pair 10^u10^v acts by (9Y + 3 + 2^(u+1))/2^(2+t); recurrence 9C′ = 8C + a − 2^(d′) b, d′ = d + 1 − t | **correct** | Re-derived. With d′ + 2 + t = d + 3, the 2^d Y terms collect into 8C. |
| 3 | C > −2 while savings are nonpositive | **correct** | 2^(d′) b ≤ 5 for t = 0 and ≤ 3·2^(1−t) + 4 ≤ 7 for t ≥ 1, so 9C′ > −16 + 5 − 7. |
| 4 | At d = 0 and j > 0, C = Y − X_i is even | **correct** | Both are odd inputs at group starts. |
| 5 | Reference sum ≤ 7(1 − (8/9)^j); **rival sum ≥ 1 − 9^(−j)**; hence C < 6 | **correct with fix** | The rival's minimum, with all odds first, is Σ 2^(h−1)/3^h = **1 − (4/9)^j**, not 1 − 9^(−j). At j = 1, the pair 11 already gives 1/3 + 2/9 = 5/9 < 8/9, so the stated bound is false. The conclusion survives: C < 7 − 7(8/9)^j − 1 + (4/9)^j < 6, because 7·2^j > 1. So C ∈ {0, 2, 4}. |
| 6 | A first positive saving needs d = 0, t = 0, d′ = 1, and then 9 ∣ 8C + a − 10 forces C = 4 after an A | **correct** | Checked mod 9 for C ∈ {0, 2, 4}, a ∈ {5, 7}: only (4, 5) gives 27. At j = 0, C = 0 gives a − 10 ∈ {−5, −3}, not divisible by 9. |
| 7 | **Offset four, next letter B** (requested): X_i ≡ 1 mod 8, Y = X_i + 4 ≡ 5 mod 8 opens 100, so the first pair takes at least 4 steps and an earlier positive saving would follow | **correct** | 5 mod 8 → even → even. The other j − 1 pairs would take at most 3j − 4 < 3(j − 1) steps. That is a positive saving at an earlier reverse boundary, which contradicts "first". |
| 8 | **Offset four, next letter A** (requested): Y ≡ 7 mod 8 gives 111 and reaches 3X′ + 14; then 3X+14 → A: 9X′+44, B: 3X′+14; 9X+44 → B: 3X′+14; no A after 9X+44; the rival stays strictly above the reference | **correct** | I re-derived all three maps and their residues: 3X + 14 ≡ 7 (A) or 1 (B) mod 8, and 9X + 44 ≡ 5 mod 8 (opens 100 = 3X′ + 14). The only adjacent As are at (0,1) and (1,2), and i ≥ 1, so 9X + 44 is followed by B. The orbit is deterministic, so the rival never equals X_k. **Decisive test** (own_offsets.py): an exhaustive pair-grouped inverse walk over 284 scans (all allowed words through 12 letters, two lifts). At d = 0 only C = 0 occurs, never 4, and there is no positive saving. On W54's control A⁴B⁹A²B², C = 4 appears (after an A) immediately before the positive saving by 414,570,096,750,591. |
| 9 | Other odd counts: 2j ≤ 2k gives multiplier ≤ λ^j; more than 2k by truncation; 2j + 1 needs zero saving, no extra evens, 1 ≤ k − j ≤ 3, X_i ≡ 1 mod 3 after A, Y ≡ 2 mod 3 | **correct** | (3/2)λ^j 2^(d−e₀−u) > λ^k forces d = e₀ = u = 0 and λ^(k−j) < 3/2, so k − j ≤ 3 because λ³ < 1.5 < λ⁴. X_i = (9X + 5)/8 ≡ 1 mod 3. Y = (3W + 1)/2 ≡ 2 mod 3, while X_i, X_i + 2 ≡ 1, 0 mod 3. The case j = 0 (one odd step, i = k ≤ 3) is also covered. |
| 10 | **Partial prefixes** (requested): reduce to b ≤ a by the final-segment trick, lift the reference by 2^n h to complete the triple and the rival by 2^m 3^(a−b) h, append the common future | **correct** | Both endpoints move by 3^a h, so the multiplier ratio is preserved. The completed word is a prefix of an allowed word, and the full-block theorem allows any positive rival. own_shortcut.py checks every prefix length, including those inside a triple, and finds nothing. |
| 11 | Theorem as a whole | **correct** | own_shortcut.py (independent pruning: b ≤ a and fewer evens than the reference; any positive start; not required to pass) checks 375 allowed words of 4 to 14 letters with two lifts each and every prefix where applicable, plus 60 random allowed words of 23 letters with 3 lifts each: 0 shortcuts. The positive control finds (621,855,145,125,887; 49; 33). W58's check56 independently gives 144 tails and the control. |
| 12 | The random subfamily AAAB(ABUB)^∞ passes W47's window tests almost surely | **correct** | Free positions repeat with period 4. A displacement not divisible by 4 compares free bits with fixed ones. A displacement divisible by 4 compares free with free along disjoint chains (paths, never cycles), so the XORs are independent fair bits. The union bound over O(m²) pairs is summable. Sanity run (own_windows.py, windows of length m, starts ≤ 18m): the smallest disagreement count rises 0, 1, 3, 16 for m = 32, 64, 128, 256. The longest run is 3. |
| 13 | "Frequent switching can coexist with complete avoidance of stronger shorter paths" (N91 title); "no single positive integer realises all these prefixes almost surely" | **correct, with a scope note** | Correct for parity words, against rivals that are both *shorter* and *stronger*. It is not complete avoidance of meetings. Under review-W52's general lemma, a smaller passing start whose path runs *through* z rules z out. For AAAB·(BAB)³, 1,371 of 3,000 integer realisations have one (all z ≡ 2, 4, 5, 8 mod 9; own_scope.py). These witnesses depend on z mod powers of 3, which no parity word fixes. Suggest "in parity words" in the title. |

## 5. W57 and W58: claims

| # | Claim | Verdict | Objection / test |
|---|---|---|---|
| 1 | With x = 2u − 5, digit d = 8F(u) − 9u, F(u) = ⌈9u/8⌉: d = 0 is A, d = 1 is B; u ≡ 0 or 7 mod 8; pairs AA, AB, BA, BB need u ≡ 0, 56, 7, 63 mod 64 | **correct** | (9x + 5)/8 = 2(9u/8) − 5 and (9x + 7)/8 = 2(9u + 1)/8 − 5. 9⁻¹ ≡ 57 mod 64. own_tail.py lists [7, 56, 63]. |
| 2 | Excluding the tail excludes the family; an infinite positive realisation would diverge | **correct** | u₃ ≥ 3 at block 3 (x₃ > 0), and F(u) ≥ 9u/8. |
| 3 | u ≡ −Σ d_i 8^i 9^(−i−1) mod 8^n | **correct** | From 8^n u_n = 9^n u₀ + Σ d_i 8^i 9^(n−1−i). |
| 4 | **M₅₆ = 1,757,005,233,341,168,997,617,774,376,331,015,505,287**; it passes 57 letters and fails the 58th | **correct** | tail56.py and verify_tail56.py (W58) both give it. My meet-in-the-middle, a different join on the quotient by 8^h, gives it at two splits (26/30 and 31/25). It agrees with brute force for n ≤ 18. **M₅₇ = M₅₆. My value M₅₈ = 20,693,163,619,743,062,435,978,042,030,089,743,254,919** (11.8 × M₅₆). |
| 5 | M_n is nondecreasing; bounded exactly when one positive integer realises an infinite tail | **correct** | Checked nondecreasing for n = 2 to 40. A bounded nondecreasing integer sequence becomes constant. |
| 6 | A rival t with multiplier P > λ^k has t < z + 7; with equal odd counts and saving d, 2^d t < z + 7 | **correct** | X + 7 ≤ λ(X_prev + 7) per block, and the endpoint is at least P·t for a positive start. |
| 7 | After q copies of A, t = (z + 5)/2^(q+1) − 1 reaches y = (x + 3)/2 in 2q odd steps, saving q + 1 with equal odd counts | **correct** | t + 1 ≡ 0 mod 2^(2q), so 2q odd steps give (3/2)^(2q)(t + 1) = y + 1. check56 covers q ≤ 100 and own_approach.py covers q ≤ 10. |
| 8 | After q copies of B, for q ≥ 6 no shorter stronger route through the 50-step suffix; the bound max(1, (2/5)λ^q) comes from lifting to −2 | **correct, and q ≥ 6 is sharp** | −1 stays at −1, and the only way into −2 through 3 is ·→3→4→2 (multiplier 3/4). Otherwise odd magnitudes are at least 5. For q ≤ 5 the empty approach (y itself, multiplier 1 > λ^q/2) is already a stronger rival. own_approach.py finds no approach into y with multiplier > λ^q/2 for q = 4 to 10. This is a raw-multiplier comparison: B^q itself fails the passing test at step 2, as W57 notes. |
| 9 | W58 scripts and outputs (144 tails, control, 606 approaches, minimum table) | **correct** | Test suite: 9 tests, OK. The table is byte-identical. The (d, c) finite-state "children" certificate agrees with everything, but W58 does not derive its bounds (0 ≤ C < 7·2^D, parity) in enough detail to referee. It is not needed: the W56 proof and the two direct searches carry the claim. |

## 6. Sign-blindness test (3n−1 mirror: cycles through 1, 5 → 7 → 10 → 5, and 17)

- **W54's barrier is sign-blind.** Under x ↦ −x, 3n+1 on negatives is 3n−1 on positives. So the −5 comparison for 3n+1 *is* the mirror's positive cycle 5 → 7 → 10 → 5, whose parity word is exactly 110. For the mirror, start 8^k h + 5 and compare with +5. own_shortcut.py finds 0 shortcuts in the same 936 prefixes. **The sign enters only in "the word cannot persist":** 8^k ∣ z + 5 is impossible for z > 0, while for the mirror 8^k ∣ z − 5 is solved by z = 5, the cycle.
- **W56's theorem is sign-blind.** For the mirror, C changes sign (offsets 0, −2, −4) and the relations become 3X − 14 and 9X − 44. These equal X only at X = 7 (the mirror cycle) or X = 5.5. X = 7 has no A-predecessor among the blocks, so an A-opening never reaches it. Computationally the mirror gives identical results: 375 + 60 words with no shortcut, C = −4 only in the control, and the control shortcut at (·; 49; 33). Since W56 only *disproves* an implication about words, its sign-blindness is no defect. But it also means W56 says nothing that separates Collatz from 3n−1.
- **W57 is where the sign must enter.** F(−1) = ⌈−9/8⌉ = −1 and −1 ≡ 63 mod 64, so u = −1 satisfies the residue condition forever (BB…). That is x = −7 on the negative cycle −7 → −10 → −5. In the mirror the same reduction gives ⌊9u/8⌋, where u = 1 (x = 7 on the cycle 5 → 7 → 10) is a positive solution. So any proof that M_n is unbounded must use the positivity of u in an essential way.
- **Cycle thresholds:** none of W54–W58 concerns cycles, and none claims a threshold. F1–F6 and the 2075 / 3781 / 28955 / 44247 values are untouched. **No 3781 → 2331.**

## 7. Corrections and suggestions for the author

1. **W56, "Only one offset could allow a saving":** replace "at least 1 − 9^(−j)" by "at least 1 − (4/9)^j", and add "since 7(8/9)^j > (4/9)^j, C < 6 still follows".
2. **N90 title and W54 opening:** say "first equal-odd-count meeting at 31 steps". Fewer-odd shorter rivals and 3-adic through-z witnesses act earlier on 3 mod 8 starts.
3. **N91 title and W56 summary:** say "in parity words" and "shorter paths of larger multiplier". The wider meeting lemma still removes about 46% of integer realisations, through their residue mod 9.
4. **W54 barrier:** note the free strengthening that, for b ≤ 2k, rivals of *any* length are bounded by (9/8)^k.
5. **W57:** say that q ≥ 6 is sharp (for q ≤ 5, y itself wins), and add M₅₈ if useful. State the sign point explicitly: the fixed point u = −1 (the cycle through −7) satisfies the residue condition, so a proof must use u > 0.
6. **W58:** either derive the finite-state bounds in the text or label the certificate as a consistency check.

## 8. Reproduction

All files are in experiments/reviews/review-W54-W58-N90-N91/. The docs/ folder holds the documents as fetched: W54.v2, W55.v1, W56.v2, W57.v1, W58.v1, N90 and N91. Each .out file has a matching .err file with the /usr/bin/time -l statistics.

**Verbatim (verbatim/W55/ and verbatim/W58/, extracted from the documents and run unchanged):**
- python3 -m unittest test_meeting test_gap test_equal test_bridge: **Ran 10 tests … OK** (3.2 s).
- python3 bridge.py: both meetings replayed, endpoints 700,480,757 and 6,140,741,986,689,212 → bridge.out.
- python3 gap.py: None for lengths 3 to 30, then 31 (431420699, 13481895, '1101111110110110110110110000101', '11101101011111111111011100') (2.1 s) → gap.out.
- python3 meeting.py → meeting.out. Identical to W55's broader table (forward_doc.txt and broader_doc.txt hold the document tables), apart from two extra rows for lengths 1 and 2.
- c++ -std=c++17 -O3 meet_equal.cpp; ./meet_equal 31 → meet_equal31.out, byte-identical to W55's forward table. The stderr witness line matches (10.7 s, 0.49 GB).
- python3 check56.py: **144 tails, control found, 606 approaches checked**.
- python3 -m unittest test_switch56 test_tail56: **Ran 9 tests … OK** (1.4 s).
- python3 tail56.py → tail56.out, byte-identical to W58's table (3.8 s). python3 verify_tail56.py prints the same M₅₆ (6.3 s). python3 switch56.py prints the state trace and Control (621855145125887, 33, 49).

**Own (own/):**
- own_meet.cpp → own_meet31.out: an independent depth-first enumeration of passing words to length 31, one pass per odd count. It counts family words with a shorter same-key partner at **any** lift: 0 at lengths 3 to 30, 1 at 31. Every any-lift count equals W55's k = 0 count. First witness z = 431,420,699, y = 13,481,895 (22 s, 0.97 GB).
- own_shortcut.py → own_shortcut.out: an exhaustive inverse search for shorter stronger paths (any positive start, not required to pass), for 3n+1 and 3n−1. W54 barrier: 936 prefixes, 0. W56 rule: 375 words (all prefixes for tails of 0 to 3 and 10 letters, two lifts), 0. 60 random 23-letter words with 3 lifts, 0. Controls as reported (25 s).
- own_offsets.py → own_offsets.out: an instrumented pair-grouped inverse walk recording C at zero saving. For the allowed words only C = 0 occurs. The control shows C = 4 (or −4 in the mirror) and then the positive saving (0.4 s).
- own_tail.py → own_tail.out: my own meet-in-the-middle for M_n, checked against brute force for n ≤ 18. M_n is nondecreasing to n = 40. M₅₆ at two splits equals W57's value. M₅₇ = M₅₆; M₅₈ = 20693163619743062435978042030089743254919; residues [7, 56, 63]; F(−1) = −1 (134 s total, 156 MB).
- own_approach.py → own_approach.out: W57's two approach claims for q ≤ 10. The A-rival saves q + 1. The B-approach has a stronger route only for q ≤ 3 among nonempty approaches (and y itself wins for q ≤ 5) (0.2 s).
- own_windows.py → own_windows.out: window statistics of the random W56 word for m = 32 to 256 (5 s).
- own_scope.py → own_scope.out: through-z witnesses among 3,000 integer realisations of AAAB(BAB)³: 1,371, exactly the starts that are 2, 4, 5 or 8 mod 9 (plus 37 that are 1 mod 9) (0.3 s).

## 9. Plain-language summary

1. W54 finds the first case where a number that is 3 mod 8 is "overtaken" by a smaller number reaching the same value sooner with the same number of odd steps: 431,420,699 and 13,481,895, after 31 steps. That is correct and is the first such length. My own search, which also allows larger members of the same classes, agrees.
2. The proof that the repeating pattern 110 can never be overtaken (by comparing with the loop −5 → −7 → −10 → −5 of negative numbers) is correct, including the hard case with many odd steps.
3. W56 shows that a pattern can switch often, as W47 requires, and still never be overtaken in that sense. The proof is correct after fixing one wrong inequality that does not change the conclusion. It is about patterns only: it does not produce a number that escapes, and other kinds of overtaking still remove many real starts.
4. W57 turns the question for a single number into a clean one about the rounding map ⌈9u/8⌉. Its 40-digit record minimum is correct. Proving the minima grow forever must use that u is positive, because u = −1 satisfies the condition forever.
5. Nothing here concerns loops, so the project's loop thresholds stay as they are (3781 stays).
