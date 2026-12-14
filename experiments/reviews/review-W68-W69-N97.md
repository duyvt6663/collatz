# Referee report: recurrence order of the smallest starts and the arbitrary-coefficient bound (W68, W69, W70; N96, N97)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W68 v3 ("Do the smallest starts admit shorter recurrences?"), W69 v1 ("Why even enormous rational coefficients cannot rescue a short recurrence"), W70 v1 ("Replay the recurrence comparison and the 57-letter rank check"), map items N96 and N97 (revision 891), and the author's request in note #760 on N97. For context and inputs I read W57 v1, W66 v1 (the divisibility lemma that W69 cites), review-W54-W58-N90-N91.md, experiments/friends/growth-audit/REPORT.md, and review-W13-W16.md for the format. review-W65-W67-N95.md did not exist when I finished (its folder was empty), so I checked the W66 lemma myself (section 1). I wrote no map items, docs or notes.
**Prior art:** none of the documents claims novelty, so I ran no web search (section 1 gives context from memory, clearly marked).
**Evidence:** the eight W70 scripts, extracted verbatim and run unchanged, and six scripts of my own (section 8). All of this is light compute. The slowest script is the verbatim 64-control batch: 29 s and 20 MB.

## 0. Verdict in one paragraph

**W69's theorem is correct. I found no invalid step, and the three steps the author asked about all hold.** (1) The shifted row omissions extend each failure interval to the left by at most √n and cost o(n). (2) Stripping the factors of 8X − 9 keeps the coefficient sum bounded, by Gauss's lemma and |8a − 9b| ≥ |b|, and the backward divisibility 8^(b−i) | f_i is right. (3) The split at t = 0 gives exactly the two alternatives, x + h + g ≥ α or h ≥ β(1 − g/α). So a single positive start that lasted forever in W57's three-residue problem would force the shortest rational recurrence for its first n letters, allowing a fixed number of failure intervals of total length o(n), to have order at least about 5.36% of n. That holds whatever the coefficient size. **Every W68 number reproduces exactly**, both with the author's scripts and with my own exact solver, which agrees on all 2,210 words. The mean orders are 17.444 against 17.373 for the 27 distinct starts with two failure intervals, and the 57-letter rule copies letter i + 17 into i + 25 with failures at i = 13, 14, 15, 29. **The limits matter more than any single step.** The theorem rests on the Subspace Theorem, so it is *ineffective*: it gives no length beyond which 5.36% applies, and no finite experiment can test it. It is also *sign-blind*. It applies word for word to the 3n − 1 mirror, whose cycles sit exactly at the two starting values (0 and 1) that its hypothesis R_n ≥ 2 excludes. So it cannot separate Collatz from the mirror. **Nothing here concerns cycles. No threshold changes: 3781 stays, and nothing licenses 3781 → 2331.** On the author's question: the smallest starts behave like the minimum of F(n+2) independent random residues. Their size and their plateau count match that model to within 0.06 base-8 digits on average and 7 against 6.5 plateaus. So any statistic of the minimizing *word* should match its controls, which is what W68 found. A better test tracks the start itself, or the value at 9/8 of the recurrence polynomial (section 5).

## 1. Inputs, conditional steps and context

| Ingredient | Where used | Status |
|---|---|---|
| W66 §2 divisibility lemma (Schlickewei's p-adic Subspace Theorem, Bilu Thm 2.3, places ∞, 2, 3; arbitrary nonzero integer auxiliaries weighted by their {2,3}-free part C(X_j)) | W69 §4, the only deep input | **Correct (my check; not yet independently refereed in its W66 form).** The product over the places of the coordinate forms is |X_0||X_0|_3·|L|_2·∏C(X_j). Forms at 2 are independent because L has coefficient 1 on X_0. In the minimal-r elimination, h_0 = 0 follows from X_j/X_0 → 0. Removing one auxiliary leaves fixed rational coefficients and drops a factor C(X_j) ≥ 1, and the base case r = 0 gives C(X_0) ≥ 1. The growth audit refereed the S-unit special case (W47). **Ineffective:** no explicit threshold. |
| Siegel-type pigeonhole (W69 §1) | small integer annihilator | Standard; checked in §2 item 3. |
| Rational-base (9/8) expansions; Mahler Z-number-type questions | framing | Context only, from memory and not searched: Akiyama–Frougny–Sakarovitch (rational base numeration, cited in the growth audit), and Adamczewski–Bugeaud's use of the p-adic Subspace Theorem against low-complexity expansions. W69's mix of "low complexity → Subspace" is in that tradition. W69 claims no novelty. |
| Identification with W57 | W68, W69 | W69's v is W57's u + 1, with A encoded as 1. Then 8v' = 9v − e with e = v mod 8, and R_n = M_n + 1. stats68.py asserts this. The documents never say it in words (fix 1). |
| **Unsupported steps** | — | None. |

## 2. W69 / N97: claims

Notation as in W69: α = log₉8 = 0.946395, β = log₉(9/8) = 0.053605, h = r/n, g = G/n, x = log₉R_n / n, λ = 9/8.

| # | Claim (section) | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | **Shifted row omissions** (§1, requested): with w = ⌈√n⌉ and l = r + w, drop starts i with i + j exceptional for some j ≤ w. Each interval grows left by at most w, so the cost is at most Kw = o(n) | **correct** | Row i (letters i..i+l) carries shift j of the rule exactly when original equation i + j holds and i + j + r ≤ i + l. So the bad rows are ∪[a − w, b), still K intervals. The right end loses w rows, because the domain becomes [0, n − l): that is also o(n), and W69 leaves it implicit (fix 2). |
| 2 | The w + 1 shifts are independent and lie in the kernel, so rank d ≤ r | **correct** | Their lowest nonzero positions differ, and this holds even if c_0 = 0. l + 1 − (w + 1) = r. |
| 3 | Pigeonhole: with M = (n+2)^⌈2n/w⌉, (M+1)^(l+1) > ((l+1)M+1)^d, so a nonzero integer P with ‖P‖₁ ≤ B = (l+1)M kills every retained row, and log B = o(n) | **correct** | ((l+1)M+1)^d ≤ (l+1)^d (M+1)^d, and (M+1)^(w+1) > M^w ≥ (n+2)^(2n) ≥ (l+1)^n because l + 1 ≤ (n+2)². Two vectors with equal images under d independent rows differ by a vector that kills all retained rows. log B = O(√n log n). |
| 4 | **Stripping 8X − 9** (§2, requested): P = (8X−9)^a S, S integral (Gauss), ‖S‖₁ ≤ B | **correct** | 8X − 9 is primitive. ‖(8X−9)T‖₁ = ‖8XT − 9T‖₁ ≥ 9‖T‖₁ − 8‖T‖₁. Iterate a times. |
| 5 | **Backward divisibility** (§2, requested): on a gap [u, b) of retained starts, (8E−9)^a f = 0 gives 8^(b−i) \| f_i. Since \|f_i\| ≤ B, f vanishes except in the last ⌈log₈(B+1)⌉ places of each gap. Covering those keeps the interval count bounded (at most K + 1) and the cost G + o(n) | **correct** | Induction from b − 1: a term with i + j ≥ b carries 8^j with j ≥ b − i, and a term inside the gap gets 8^(b−i−j)·8^j. The coefficient of f_i is (−9)^a, which is odd. Every f_(i+j) used exists because deg S + a ≤ l. own_w69.py: 300 random gaps (a ≤ 4, length ≤ 12), all 1,885 entries divisible as claimed. This is the step that "avoids paying a length penalty per factor", and it does. |
| 6 | §3: y_i ∈ [0, 1], 8y_{i+1} = 9y_i − e_i, v_i − y_i = λ^i(R_n − y_0), z_i = λ^i S(λ)(R_n − y_0) + S(E)y_i, \|S(E)y_i\| ≤ B | **correct** | Σ8^k/9^(k+1) = 1. own_w69.py verifies the decomposition exactly (Fractions) for the three 57-letter witnesses. The largest \|S(E)y_i\| is 10.5, 1.06 and 0.145, against ‖S‖₁ = 57,911, 24 and 2. |
| 7 | 8^(−l) ≤ A ≤ Bλ^l R_n, and t ≤ (α/β)l + o(n) | **correct** | 8^(deg S)·S(9/8) is a nonzero integer, and R_n − y_0 ≥ 1 because R_n ≥ 2 ≥ 1 + y_0. **This is where R_n ≥ 2 is used** (section 6). ln 8 / ln λ = α/β = 17.655. |
| 8 | If h < β(1 − g/α), then m = n − l − t ≥ (1 − h/β − o(1))n > (g/α)n, \|z_t\| ≥ (n−1)B, and 8z_{i+1} = 9z_i − f_i | **correct** | 1 + α/β = 1/β. Every z used needs letters only up to n − l + deg S ≤ n. |
| 9 | §4 telescoping: 9^m z_t − Σ8^a 9^(m−b) D_{a,b} = 8^m z_{t+m}, \|D\| ≤ B·9^(b−a), auxiliary ratio ≤ (8/9)^a B/\|z_t\| ≤ 1/(n−1), product ≤ 8^(−m)\|z_t\|·9^(G+o(n)) | **correct** | Exact identity checked on all three 57-letter witnesses. C(X_j) = C(D_{a,b}) ≤ \|D_{a,b}\|. There are at most K + 1 intervals, so B^(K+1) = 9^(o(n)). |
| 10 | **Split at t = 0** (requested): if t = 0, \|z_0\| ≤ 2Bλ^l R_n and the normalized log is ≤ x + h + g − α; if t > 0, minimality gives \|z_t\| ≤ (λn + 1)B and the bound is ≤ g − α(1 − h/β) | **correct** | t = 0: m = n − l, so −α(1−h) + βh + x + g = x + h + g − α, using α + β = 1. t > 0: λ^(t−1)A < nB. Both cases contradict the lemma along any subsequence where both alternatives fail by a fixed margin. Compactness (h, g ∈ [0, 1], x ∈ [0, α]) turns this into a liminf statement. |
| 11 | Consequences: fixed start (x = 0) gives liminf r/n ≥ β = 5.3605% when G = o(n), and β(1 − 0.1/α) = **4.794%** with 10% covered; with R_n < 8^d at n = 2d + 1, h ≥ min(α/2 − g, β(1 − g/α)); and r + G = o(n) gives log₈R_n/n → 1 | **correct** | For g < α, β(1 − g/α) ≤ α − g, so the weaker alternative always holds. Constants recomputed (own_w69.out). |
| 12 | "Compatible with the high observed orders in W68"; "no numerical cutoff for finite experiments" | **correct, and this needs stressing** | The observed orders are 0.44n (minimum, n = 57) and 0.465n (controls). The theorem's scale is 0.054n, and the constant behind its o(n) is ineffective. So W68 data can neither confirm nor strain W69. |
| 13 | N97 summary | **correct with fix (wording)** | "Shift by up to ⌊√n⌋ + 1 positions" should read "use ⌈√n⌉ + 1 shifted copies". Add "ineffective (no explicit length)" and "the 5.36% is a lower limit as n → ∞". |

## 3. A free strengthening, and what produces the 5.36%

The constant β enters only through the worst-case Liouville bound \|S(9/8)\| ≥ 8^(−deg S) in item 7. If the recurrence has integer coefficients with log‖c‖₁ = o(n) (every W68 witness does), step 1 is unnecessary: take P = c. Then rerun §3–4 with the actual value s = lim log₉\|S(9/8)\|/n. For a fixed start (x = 0), my derivation from W69's own steps (not machine-checked) gives:

- **if \|S(9/8)\| is not exponentially small (s ≥ 0), then h ≥ α − g**, about 94.6% of n as g → 0;
- if \|S(9/8)\| = 9^(−σn + o(n)) with σ > 0, then h ≥ 1 − g/α − σ/β. Since σ ≤ αh, this gives back W69's β(1 − g/α).

So the 5.36% bound applies only to recurrences whose characteristic polynomial, after removing the factors 8X − 9, nearly vanishes at 9/8. For copy rules X^r − X^j, S(9/8) = λ^j(λ^(r−j) − 1) is never small, and the strengthened bound gives r + G ≥ (α − o(1))n, in agreement with W66 §3. For arbitrary huge coefficients, step 1 replaces c by the pigeonhole polynomial P, and the statement then concerns P's factor S, not c. In the data, none of the 2,210 two-interval witnesses has an 8X − 9 factor. The median of log₉\|S(9/8)\|/n is +0.054 for the minima and +0.037 for the controls. The most negative values are −0.047 and −0.086.

## 4. W68, W70 / N96: claims

| # | Claim | Verdict | Objection / test |
|---|---|---|---|
| 1 | 57 letters: orders 29 / 27 / 25 for no failures / one interval / two intervals; rule e[i+25] = e[i+17], failing at i = 13, 14, 15, 29 (letters 38, 39, 40, 54) | **correct** | bench68 witness {17: −1, 25: 1}, D = (13, 14, 15, 29). Recomputed directly. own_orders gives 29 27 25. |
| 2 | Copy from the first position: best order 46. 56 of 64 controls do at least as well; 1 control reaches order ≤ 25 | **correct** | stats68 and own_stats both give 56 and 1. |
| 3 | 27 distinct starts (7 repeats); means 20.56/20.59, 18.30/18.25, **17.44/17.37**; 6 below, 13 tied, 8 above the control median | **correct** | own_stats: 20.556/20.589, 18.296/18.252, 17.444/17.373, 6/13/8. |
| 4 | All 34 lengths: 17.09 vs 17.21; 15 distinct starts with n ≥ 40: 21.80 vs 21.64 | **correct** | 17.088/17.205 and 21.800/21.639. |
| 5 | Coefficient sum capped at 2: 22.48 vs 22.60; copy anchored at position 0: 28.44 vs 27.63 | **correct** | 22.481/22.595 and 28.444/27.630 (my independent brute force for both). |
| 6 | Figure caption: "the largest difference is at length 30, where only four letters are As" | **correct with fix** | True on the 27 distinct starts. Over all 34 lengths, length 29 (same start) is larger: 3 − 7.91 = −4.91 against 3 − 7.38 = −4.38. I could not view the figure, so say which set it plots. |
| 7 | Controls uniform over no-AA words with the same number of As (sorted sample plus offsets 0..a−1) | **correct** | It is a bijection onto position sets with gaps ≥ 2 inside [0, n−1]. own_words.py checks length, no AA, the A count and 65 words per length. |
| 8 | Removing four rows moves the balance by about two orders | **correct (heuristic)** | It holds on average: the mean gain from no failures to two intervals is 3.33 for controls. Note that at n = 29–30 the minimum's gain is 12, because that word has only 4 As. |
| 9 | W70: four erased rows suffice; feasibility is monotone in the order; the left-nullspace rejection is exact | **correct** | Enlarging the erased set only helps, and a cover with fewer rows can be padded inside the row range, merging runs. Shift (0, c) to go up one order. The test is t ∈ span(H_D) ⟺ Yt ∈ span(Y_D), with Y a left-nullspace basis of H. |
| 10 | W70: 1,323 of 1,335 two-interval placements at order 24 have full column rank mod p; the other 12 have a pivot in the last column over Q | **correct** | verify68 prints "2 25 1335 12" and its assertions pass. |
| 11 | Minima n = 24..57 (inputs68) | **correct** | own_minima.cpp (brute-force digit lifting, all no-AA words) matches every value for n = 24..36. M₅₆ = M₅₇ was confirmed independently in review-W54-W58 (two splits). Lengths 37–55 rest on the author's meet-in-the-middle only. That is a different algorithm from my brute force, and it agrees wherever both run. |
| 12 | N96: "no consistent recurrence advantage" | **correct** | Every midrank in stats68.out lies between 0.43 and 0.60. |

## 5. The author's question: mechanisms tied to persistence of one start

**Why W68's null result is expected.** The minimizing word at length n is chosen only by its residue mod 8^n. If the F(n+2) admissible words had independent, uniformly distributed residues, then log₈M_n ≈ n − log₈F(n+2), and the old minimizer would survive one more letter with probability 2/8 after a B and 1/8 after an A. The data fit this model closely (own_w69.out):

- log₈M_n − (n − log₈F(n+2)) has mean −0.06 and standard deviation 0.59 over n = 24..57. Equivalently, x_n = log₉(M_n+1)/n stays between 0.71 and 0.75, against the predicted α(1 − log₈φ) = 0.727.
- There are 7 plateaus (M_{n+1} = M_n) among 33 steps, and the model predicts 6.5.

Under this model the residue is independent of the word's combinatorics. So the recurrence order of the minimizing word should match its controls, and it does. Order is a property of the word, while persistence is a property of the residue.

**Tests that use the persistence itself:**

1. **The start, not the word.** A persistent start means M_n is eventually constant, so x_n → 0 (W57). Track the residual log₈M_n − (n − log₈F(n+2)) and the plateau lengths. Under the model a plateau of L steps has probability of about 0.2^L. A persistent start would show as a residual drifting down linearly. This is cheap to extend with the existing meet-in-the-middle code.
2. **Recurrence order together with the value at 9/8** (section 3). For a persistent start, a recurrence of order below (α − g)n must have \|S(9/8)\| exponentially small. Recording log₉\|S(9/8)\|/n next to the order makes the test sharper than order alone. Two caveats: the minimal-order witness is not canonical (W68 says so), and every constant is ineffective. So this can rank structures but cannot exclude anything at finite n.
3. **The real number ξ = R − y₀.** A fixed start means v_i = λ^i ξ + y_i with v_i ≡ 0 or 1 mod 8. That is, the numbers ξ(9/8)^i/8 mod 1 stay within distance 1/8 of 0: a Mahler Z-number-type condition, as W57 already notes. To my knowledge, the known spread bounds for ξ(p/q)^n (Flatto–Lagarias–Pollington type, about 1/p) are weaker than the 1/4 window needed here. So this route needs new input. I did not search the literature for this point.

## 6. Sign-blindness test (3n − 1 mirror: cycles through 1, 5 → 7 → 10 → 5, and 17)

- **W69 holds word for word for the mirror.** The mirror's block coordinate y = (x − 5)/2 obeys the same 8y' = 9y − e with y mod 8 ∈ {0, 1} (growth audit, section 4 table), and W69 assumes nothing about which words are allowed.
- **The theorem does not conflict with the mirror.** The mirror's cycle 5 → 7 → 10 sits at y = 0 and y = 1, the constant words, which have recurrence order 0. In Collatz the same two values, v = 0 and 1 (u = −1 and 0), are the negative cycle through −5 and −7. **The hypothesis R_n ≥ 2 excludes exactly these in both systems.** It enters only in item 7 (R_n − y₀ ≥ 1, so A > 0). The mirror's 17-cycle has 7 odd steps in 18, below the 2-in-3 rate of the triple family, so it does not lie in this family. So W69 proves nothing that fails for the mirror. It is a true necessary condition in both systems.
- **Where the sign would have to enter:** nowhere in W69. To rule out a persistent positive start in Collatz but not in the mirror, a proof must use the allowed-pair structure of positive u (W57's {7, 56, 63} mod 64, and F(−1) = −1 as the negative-cycle obstruction). W69 does not use it, as its last section concedes.
- **Cycle thresholds:** W68–W70 do not concern cycles and claim no threshold. F1–F6 and 2075 / 3781 / 28955 / 44247 are untouched. **3781 stays; there is no basis for 3781 → 2331.**

## 7. Corrections and suggestions for the author

1. W68/W69: say once that v = u + 1 (A encoded as 1), so R_n = M_n + 1 in W57's notation.
2. W69 §1: note that the domain shrinks to [0, n − l), losing w = o(n) rows at the right end, and that §2 can add one interval (the last gap), so there are at most K + 1.
3. W69 statement and N97: add "ineffective". The 5.36% is a lower limit with no explicit length, and any finite order is consistent with it.
4. W69: add the strengthening of section 3. For subexponential coefficients and a fixed start, order ≥ (α − g − o(1))n unless \|S(9/8)\| is exponentially small. This shows that β measures only near-roots at 9/8.
5. W68 figure caption: say "length 30 among the 27 distinct starts" (length 29, with the same start, is larger over all 34).
6. N97: "⌈√n⌉ + 1 shifted copies" instead of "up to ⌊√n⌋ + 1 positions".
7. Next experiment: replace word statistics with start statistics (section 5, test 1). Of everything here, that is the one that measures persistence directly.

## 8. Reproduction

All files are in experiments/reviews/review-W68-W69-N97/. The docs/ folder holds the documents as fetched: W57.v1, W66.v1, W68.v3, W69.v1, W70.v1, N96 and N97. The .err files hold the /usr/bin/time -l statistics. Python 3.15.2 is the version W70 names.

**Verbatim (verbatim/, the eight W70 blocks, run unchanged in W70's order):**
- python3 -m unittest test_recur68 test_cost68: **Ran 4 tests … OK** (0.2 s) → unittest.out.
- python3 inputs68.py > minima68.txt (13 s, 68 MB): 34 lines, n = 24..57, with M₅₆ = M₅₇ = 1757005233341168997617774376331015505287.
- python3 recur68.py 0 > bench68.jsonl (0.8 s). python3 verify68.py → verify68.out: "0 29 1 0 / 1 27 28 0 / 2 25 1335 12".
- python3 recur68.py 64 > batch68.jsonl (29 s, 20 MB, 2,210 lines). python3 stats68.py → stats68.out (0.4 s). Every number in W68 appears there (sections 0 and 4).

**Own (own/):**
- own_words.py: extracts the 2,210 words → words.txt. It also asserts that controls match the minimum's length and A count, contain no AA, and number 65 per length, and that each minimum replays as e_i = v_i mod 8 with v = u + 1.
- own_orders.cpp → own_orders.out (19 s, 5 MB): an independent exact minimum-order solver. It uses the left-nullspace criterion with ranks mod 2^61 − 1, binary search over the order, all exactly-4-row erasure sets with ≤ k runs, and brute force for the capped and anchored orders. **Exactness:** every minor involved is a minor of a 0/1 matrix with at most 36 columns, and Hadamard's bound (k+1)^((k+1)/2)/2^k ≤ 1.5·10^18 is below the prime. own_brute_small.py → own_brute_small.out checks it against explicit rational elimination over every cover: **400 words** (all no-AA words of length 8 and 9 and all 256 words of length 8), **0 mismatches**.
- own_stats.py → own_stats.out: 0 order mismatches against batch68 on 2,210 words, and every W68 mean and count recomputed (section 4).
- own_minima.cpp → own_minima.out (0.3 s): brute-force M_n for n ≤ 36, equal to minima68.txt for n = 24..36.
- own_w69.py → own_w69.out (0.3 s): W69's constants; exact checks of the §3 decomposition, the bound \|S(E)y_i\| ≤ ‖S‖₁ and the §4 telescoping identity on all three 57-letter witnesses; the §1 rank bound on the 57-letter rule; the §2 backward divisibility on 1,885 random gap entries; the persistence statistics; and log₉\|S(9/8)\|/n for all 2,210 witnesses (section 3).

## 9. Plain-language summary

1. W68 asked whether the smallest starting numbers produce letter sequences that follow a short repeating rule more often than random sequences do. They do not. Every average it reports is right, and my own independent program gets the same answers for all 2,210 sequences.
2. W69 proves that if one number kept passing the test forever, its sequence could not follow any linear rule much shorter than about 1/19 of its length, however large the rule's numbers are. The proof is correct, including the three steps the author asked about.
3. The bound is about infinitely long sequences, and it comes with no explicit length, so no computer experiment can test it. Real sequences already need rules about 45% as long as themselves, so it rules nothing out in practice.
4. It works identically for the 3n − 1 variant, which has loops. So by itself it cannot be what proves Collatz.
5. The smallest starts behave like the smallest of many random numbers. So a test of whether one start persists should follow the start itself, not the pattern of its letters.
6. Nothing here concerns loops, so the project's loop thresholds stay as they are (3781 stays).
