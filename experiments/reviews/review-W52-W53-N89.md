# Referee report: the shorter-path argument for record starts (W52, W53; N89)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W52 v15 ("Why the minimum jumps • When a shorter path rules out a record"), W53 v1 ("Reproducing the 19 jumps and the shorter paths"), map item N89 (revision 881), and the author's request in note #736 on N89. Read for context: N88 and W51 v3 (the escape reduction that W52 builds on; W51 itself was not re-refereed here). Format, gates and the sign-blindness test follow `review-W13-W16.md` and `review-N13-cycle-lemma.md`. I wrote no map items, docs or notes.
**Primary sources opened (prior art):** E. Roosendaal, *3x+1 Glide Records* (ericr.nl/wondrous/glidrecs.html) and *Technical details* (ericr.nl/wondrous/techpage.html). Search hits, not reopened: Bařina, *Improved verification limit for the convergence of the Collatz conjecture* (J. Supercomputing 2025), whose sieve tests "only those numbers that (a) do not converge or (b) join the path of a lower number in k steps".
**Evidence:** the seven W53 scripts, extracted verbatim and run unchanged, plus five scripts of my own (section 6). Everything is light compute: each script runs in under 15 s and under 1.4 GB.

## 0. Verdict in one paragraph

**W52's mathematics is correct and every number in W52 and W53 reproduces exactly.** The meeting lemma is right: if a smaller start reaches the same value as a larger one with the same number of odd steps but d steps sooner, the smaller start lasts at least as long. So the larger start cannot set a record. The opening rule and its boundary cases K = 2 and K = 3 are right, and I checked them on every odd start below 2^21. The 19 jumps, the counts 16 and 15, the record 217,740,015 failing at step 395, and the shorter-path table up to 8,567 of 46,611 at length 21 all match to the digit. **The answer to the author's question is yes: other meeting relations exist, of three kinds.** (1) With equal odd counts, a different relation first appears at length 25: the passing class of 2,925,287 is ruled out only by 365,659, with z+1 = 8(y+2) rather than 8(y+1). As whole numbers, 768,679 and 192,167 meet with z+1 = 4(y+3). (2) Paths of equal length can also meet (311,291 and 311,295 at step 56), and the lemma holds there with d = 0. (3) Most importantly, the lemma works with *unequal* odd counts. It is enough that the smaller start, on arrival, has at least as many odd steps and at most as many steps, or more generally enough extra factor (section 3). **For starts that are 3 mod 8, only this third kind ever appears.** No equal-odd-count witness of any form exists for them among all starts below 2^20 or all passing classes through length 26. Yet every such start that is 2 mod 3 is ruled out by y = (2z−1)/3, and every start that is 4 mod 9 by y = (8z−5)/9. Some starts that are 0 mod 3 are ruled out by later meetings (for example 1,275 by 447). This "lies on a smaller start's path" sieve is **prior art**: Roosendaal skips numbers that are 2, 4, 5 or 8 mod 9 in glide searches. The 20 record starts (19 jumps) are exactly Roosendaal's glide records #1 to #19, and the next one, 1,200,991,791, is known (I confirm it is the next minimum, at τ = 398). **Sign test:** the lemma and the opening rule hold word for word for the 3n−1 mirror, and also for 5n+1. The "eventual goal" in W52 (a permanent survivor always has a smaller one) is false for the mirror, where start 1 never fails. So the sign can enter only through W51's fact that every 3n+1 cycle has multiplier below one. **No cycle threshold is affected.** W52 is about escape, not cycles, and claims no threshold, so 3781 stays (no 3781 → 2331).

## 1. Prior art, conditional steps, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| Coefficient stopping time τ (first j with 3^{A_j} < 2^j) | W52 throughout | **Prior art:** Terras (1976) and Everett (1977). τ ≤ the true stopping time σ, and Terras's coefficient stopping time conjecture says that they agree. W52 states the distinction correctly ("the actual orbit can still be above its start"). |
| The 20 record starts 1, 3, 7, 27, …, 217,740,015 (19 jumps) | W52 "What the 19 jumps show", W53 table | **Prior art (should be cited):** these are exactly Roosendaal's glide records #1 to #19 (with 1 added). The glide in standard steps equals τ + A_τ, e.g. 27: 59 + 37 = 96 and 217,740,015: 395 + 249 = 644, matching his table (section 6). The next record, #20 = 1,200,991,791 (glide 649), is known. W52's "the next winner is unknown from this search" is literally true but should say the literature has it. My run of W53's own binary to 1.3·10⁹ confirms m₃₉₅ = m₃₉₆ = m₃₉₇ = 1,200,991,791, which fails at 398. |
| "A smaller start whose path joins z rules z out" | W52 lemma (equal odd counts, different lengths) | **Idea is prior art; this exact variant I did not find.** Roosendaal's glide/path-record sieve checks "only those numbers … that can not be shown to … join the path of a lower number within a few steps". He also skips numbers that are 2, 4, 5 or 8 mod 9, because they "occur in the path of a lower number". His delay-record sieve (8k+4 / 8k+5) and Bařina's verification sieve use the same idea. W52's equal-odd-count, different-length form tailored to τ looks like a correct small variant. W52 claims no novelty, which is appropriate. |
| W51 escape reduction (infinitely many jumps ⇒ no divergent orbit) | W52 motivation | Not re-refereed here. W52 uses it only as motivation, and states correctly that cycles need a separate argument. |
| **Unsupported steps** | — | None among the proofs. The "eventual goal" (every permanent survivor has a smaller one) is labelled open, and it is false for the 3n−1 mirror (section 5). |

## 2. W52 / N89: claims

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Definitions: P_j = 3^{A_j}/2^j, τ, m_n; a record is a start that becomes m_n | **correct** | Equality 3^a = 2^j is impossible for j ≥ 1, so "passes" and "fails" are clean. A record is a start whose τ is strictly larger than that of every smaller start. |
| 2 | Census: every start through 268,435,456; last record 217,740,015 passes 394 and fails at 395; m₃₉₅ > 2^28 | **correct** | Reproduced by W53's binary and by my own census, which uses a floating comparison with a table-free threshold; the smallest gap |A log₂3 − j| for A ≤ 2000 is 6.3·10⁻⁵, so rounding cannot flip a decision. *Add:* m₃₉₅ = 1,200,991,791 (section 1). |
| 3 | 16 of 19 transitions have a sole survivor; e.g. 27 against 31 (fails at 56); three simultaneous losses (7 and 15, 703 and 1,407, 1,126,015 and 2,252,031), each pair with larger = 2·smaller + 1 | **correct** | `review_jump.py` prints 19 16 15. The pairs are exactly the d = 1 case of the lemma (a tie), which is consistent. |
| 4 | Example: 7 and 15 meet at 20 after 5 and 6 steps, 4 odd each, multipliers 81/32 and 81/64 | **correct** | Recomputed. |
| 5 | **Meeting lemma** (requested check): y < z meet after m and n = m + d steps (d > 0) with equal odd counts, each passing through its own arrival ⇒ τ(y) ≥ τ(z) | **correct** | I re-derived it. After the meeting both follow one path, so P_y(m+j) = 2^d·P_z(n+j). For L < τ(z) with h = max(0, L−n), P_y > 2^d through step m+h, and d further steps lose at most a factor 2^d. So y passes m+h+d ≥ L, and the case L ≤ m is covered by the hypothesis. The hypothesis "z passes n" is needed: without it, L in (m, n) is not covered, which is why K = 3 is treated separately. Decisive tests: no violation among 215,145 equal-odd-count meeting pairs with z < 2^20, 1,638 pairs on 3n+1 and 1,507 on 3n−1 for z < 2^13. *Fix (strengthening):* d = 0 works verbatim, and see section 3 for unequal odd counts. |
| 6 | Opening rule, K = 1 (fails at 2, ties 1) and K = 2 with 4 ∣ u (odd, odd, even, even, fails at 4, ties 3) | **correct** (requested boundary check) | Multipliers 3/4 and 9/16. Brute force over all odd z < 2^21: 524,287 starts with K = 1 all have τ = 2, and 131,072 with K = 2 and 4 ∣ u all have τ = 4. The K = 2 class is z ≡ 3 mod 16, and it contains 3 itself, which is why the rule says "above 3". |
| 7 | Opening rule, K ≥ 3 and 4 ∣ u: y = (z−1)/2 reaches u/4 in K+1 steps and z in K+2, both with K odd steps; y passes K+1 (3^{K−1} > 2^K); z passes K+2 when K ≥ 4 (3^K > 2^{K+2}); K = 3: z fails at 5 and y passes 4 | **correct** (requested boundary check) | w = (u−2)/3 ≡ 2 mod 4 because 3 ≡ −1 mod 4, so the path goes even then odd to (3w+2)/4 = u/4. 27 < 32 at K = 3, so z fails at step K+2 = 5. Since τ(z) = 5 ≤ τ(y), z is ruled out without the lemma. Brute force: all 65,536 starts with K = 3 and all 65,536 with K ≥ 4 below 2^21 meet at u/4 as stated and satisfy τ(y) ≥ τ(z). All 19 records above 3 obey the rule. |
| 8 | Residue-class version: same (a, endpoint mod 3^a), least representatives have equal endpoints and the shorter starts smaller; adding 2^n b and 2^m b keeps both | **correct** | Every member of a class mod 2^m shares the first m parities, so both "passes through arrival" hypotheses carry over to the whole class. In my exhaustive rescan through length 26, *every* same-key pair (420,984 of them) had equal least-representative endpoints, not merely congruent ones. |
| 9 | First extra exclusions at length 18 (121,471 / 30,367, losses 20 and 21); 8,567 of 46,611 at length 21, of which the opening rule accounts for 8,467 | **correct** | Recomputed. The opening-rule classes are a subset of the excluded classes at every length 1 to 21 (`subset_check.out`). |
| 10 | Group ledger: allowance R = ⌊log₂ p^a⌋ − V; failure at V+R+1 for the first group with b > R; 703: starts after 77 steps, allowance 3, cost 6, fails at 81 | **correct** | R ≥ 1 always, since the previous step passed. Inside a group the multiplier only falls after the odd step, so the first crossing is inside the first over-budget group. 703 was checked directly (50 odd steps used, v₂(3v+1) = 6). |
| 11 | 15 of 19 winners had more odd steps just before the decisive step, and the other 4 needed an odd step | **correct** | If b > a, then 3^b ≥ 3·3^a > 3·2^{t−1} > 2^t, so the winner passes step t whatever its parity. |
| 12 | 5x+1: 5 is the minimum for lengths 5 to 273 (269 lengths), fails at 274 after 38 laps; 7 passes 4,096 | **correct** | τ(1) = 5, τ(3) = 3, τ(5) = 274. Lap multiplier 125/128, three odd steps first. |
| 13 | "At length 21 every shorter witness selected by our search satisfies z+1 = 2^d(y+1)" | **correct as stated; it stops at length 25** (requested check) | W53 keeps only the first witness per key. I kept *all* witnesses: the relation holds for every same-key pair through length 24. **At length 25 the classes of 2,925,287 and 7,963,367 are ruled out only by 365,659 and 995,419, with d = 3 and z+1 = 8(y+2).** At length 26 two more appear (16,351,975 and 11,313,895). As whole numbers (z < 2^20): 768,679 and 192,167 meet at 832,052 after 30 and 28 steps with 19 odd steps each, so z+1 = 4(y+3). τ = 31 against 32. All are ≡ 7 mod 16. |
| 14 | "Why another relation is necessary": for z ≡ 3 mod 8 the relation forces y ≡ 1 mod 4 (d = 1) or y even (d = 2); the class passes any finite length | **correct** | Both deductions and the 2-adic construction are right. *Stronger empirical fact:* no equal-odd-count witness of *any* relation exists for z ≡ 3 mod 8. All 412,084 excluded classes through length 26 are ≡ 7 mod 8, and below 2^20 every equal-odd-count witness has z ≡ 7 mod 8. The useful relations for this class have unequal odd counts (section 3). |
| 15 | "Next target": show any permanent survivor admits a smaller survivor | **gap (labelled open), and it must use the sign and the multiplier** | False for 3n−1 (start 1 never fails and nothing is smaller). Probably false for 5n+1 (7 passes 4,096 and nothing smaller survives). See section 5. |
| 16 | N89 summary text | **correct** | It matches W52 and W53. |

## 3. The question in note #736: meeting relations outside z+1 = 2^d(y+1), especially for starts 3 mod 8

**A more general lemma (my derivation, easy to check).** Let y < z, where y reaches V at step m with a_y odd steps and z reaches V at step n with a_z odd steps. Assume each passes through its own arrival, and put ρ = P_y(m)/P_z(n) = 3^{a_y−a_z}·2^{n−m}. If ρ ≥ 2^{max(0, n−m)}, then τ(y) ≥ τ(z). *Proof:* after V, P_y(m+j) = ρ·P_z(n+j). If n ≤ m, any L > m has z passing n + (L−m) ≤ L, so P_y(L) > ρ ≥ 1. If n > m, argue as in W52 with 2^d replaced by ρ ≥ 2^{n−m}. Special cases:
- a_y = a_z, n > m is W52's lemma; a_y = a_z, n = m is a same-length merge (d = 0).
- a_y ≥ a_z and n ≥ m always qualify. n < m qualifies when 3^{a_y−a_z} ≥ 2^{m−n}.
- **V = z itself (n = 0):** any smaller start whose passing prefix runs *through* z rules z out, with τ(y) ≥ τ(z) + m.

**What the exhaustive scan finds** (`meet_scan.py`, every odd z < 2^20, every smaller y, every meeting on both passing prefixes). There are 0 violations of τ(y) ≥ τ(z) among 4.53 million witness pairs. By type: path through z (561,601 pairs), later meeting with more odd steps (3,756,518), W52's relation (215,145), equal odd counts and equal length (11, all from 311,291/311,295), and equal odd counts with another relation (1, from 768,679/192,167).

**Starts 3 mod 8.** Those with τ ≥ 6 are exactly z ≡ 11 mod 16; there are 32,768 below 2^20.

| z mod 3 | with a witness | without | witness type |
|---|---|---|---|
| 2 | 10,923 (all) | 0 | through: y = (2z−1)/3 ≡ 3 mod 4, one odd step, multiplier 3/2 |
| 1 | 4,740 | 6,182 | through (z ≡ 4 mod 9: y = (8z−5)/9 ≡ 11 mod 16, odd-odd-even, multiplier 9/8), or a later meeting with more odd steps |
| 0 | 1,322 | 9,601 | later meeting with more odd steps only (no smaller start can pass through z), e.g. 1,275 ruled out by 447: they meet at 2,153 after 4 and 12 steps with 3 and 9 odd steps, ρ = 3^6/2^8 ≈ 2.85, τ = 15 against 40 |

So the 3 mod 8 class is not immune. Its witnesses are **3-adic** (conditions on z mod powers of 3, or on later digits), not 2-adic. A key built from (a, endpoint mod 3^a) over residue classes mod 2^n cannot see them. These witnesses also never remove a whole class mod 2^n: each class contains starts that are 0 mod 3, and those can only be removed by later meetings. Consistent with this, the records include 3 mod 8 starts (27; 626,331; 56,924,955), all 0 mod 3, and **no record is 2 mod 3 or 4 mod 9**. This 3-adic part is the "occurs in the path of a lower number" sieve already used by Roosendaal. Suggested next test for the author: search over pairs (2-adic word, 3-adic digit) for unequal-odd-count meetings, and measure the share of z ≡ 11 mod 16 and ≡ 0 mod 3 that survives as the length grows.

## 4. W53: reproduction companion

| # | Claim | Verdict | Objection / test |
|---|---|---|---|
| 1 | Unit tests pass (Python 3.10+, C++17) | **correct** | 7 tests OK in 2.9 s. |
| 2 | Jump table (19 rows) and the summary 19 / 16 / 15 | **correct** | `jumps.tsv` is byte-identical to the W53 table (diff empty). |
| 3 | Shorter-path table (lengths 1–21) | **correct** | `shorter.tsv` is byte-identical (diff empty). My independent word scan gives the same "matches" column, e.g. 1,391 at length 18 and 8,567 at length 21. |
| 4 | Census overflow / horizon guards | **correct** | Neither fired up to 1.3·10⁹. |
| 5 | `compress.py` docstring "dominated when its input exceeds a/3" and the matching `if x<=w.a//3: continue` in `test_compress.py` | **correct with fix (cosmetic)** | The condition is not explained and is not needed: W52 proves the exclusion for every member of the class. Remove it or explain it. |
| 6 | "Matches persist because one can append the same continuation" | **correct** | The rescan shows new = cumulative at every length 1–21. |

## 5. Sign-blindness test (3n−1 mirror; also 5n+1)

- **The meeting lemma, its general form in section 3, the opening rule and the group ledger are sign-blind and multiplier-blind.** They use only that each step multiplies the coefficient by 3/2 or 1/2 and that equal values have equal futures. For 3n−1 the opening rule reads z = 2^K q + 1 with the same proof. The scan on 3n−1 confirms the lemma (1,507 pairs, 0 violations).
- **This does not refute W52's claims**, because they are only necessary conditions on records. In the mirror, start 1 never fails (1 → 1 with multiplier (3/2)^n), so m_n = 1 for every n and the statement "a record above 3 must …" holds vacuously. The cycle starts 5 and 17 also never fail, since their lap multipliers 9/8 and 3^7/2^11 exceed 1. Start 7 fails at step 2.
- **The "eventual goal" fails for the mirror:** 1 survives forever and has no smaller survivor. So no argument built only from these meeting tools can prove it. **The sign can enter only through cycles:** for +1 every positive cycle has multiplier below one (W51), so a permanent survivor must have an unbounded orbit. For −1 the cycle multipliers exceed one. The goal is presumably also false for 5n+1, where 7 passes 4,096 steps. A proof therefore also needs the size of the multiplier (3 < 4), not only the sign.
- **Cycle thresholds:** W52 says nothing about cycles: a cycle's minimum has finite τ because the cycle multiplier is below one. No threshold is claimed, and none of F1–F6 or the 2075 / 3781 / 28955 / 44247 values is affected. **No 3781 → 2331.**

## 6. Reproduction

All files are in `experiments/reviews/review-W52-W53-N89/`. `W52.v15.md` and `W53.v1.md` are the documents as fetched.

**Verbatim (`verbatim/`, extracted from W53 v1 and run unchanged; log in `verbatim/run.log`):**
- `python3 -m unittest test_jump test_census test_compress`: **Ran 7 tests … OK** (2.9 s).
- `python3 jump.py`: records (3; 1 2), (3; 3 4), (3; 7 7), (3; 27 59), (3; 703 81) with ledger row odd=51, total=77, room=3, cost=6, (3; 10087 105), (3; 35655 135); (5; 1 5), (5; 5 274), (5; 7 censored).
- `./jump_scan 268435456 < thresholds > jumps.tsv`: "last record 217740015 loses at 395" (2.5 s). `jumps.tsv` is identical to W53's table.
- `python3 review_jump.py`: **19 16 15**, all assertions pass.
- `python3 compress.py > shorter.tsv`: identical to W53's table, ending `21 46611 8467 8567 8567 38044`.
- Reviewer extension with the same binary: `./jump_scan 1300000000` gives the last row `217740015 1200991791 395 376 63728127 1` and "last record 1200991791 loses at 398" (11 s) → `verbatim/jumps_1p3e9.tsv`.

**Own (`own/`):**
- `own_census.c` → `own_census.out`: an independent census to 2^28 with a different failure test. It finds the same 20 records, prints τ, A and the glide τ + A (3, 6, 11, 96, 132, 171, 220, 267, 269, 282, 287, 298, 365, 401, 468, 476, 486, 502, 613, 644, equal to Roosendaal's glides #1–#19), and the residues mod 3, 8 and 9.
- `own_checks.py` → `own_checks.out`: **ALL PASS**. It covers the 7/15 and 121,471/30,367 examples; the opening rule for all odd z < 2^21 (K = 1: 524,287; K = 2 with 4 ∣ u: 131,072; K = 3: 65,536; K ≥ 4: 65,536); every record obeys the rule and none is 2 mod 3 or 4 mod 9; the predecessor families y = (2z−1)/3 and y = (8z−5)/9; the other-relation meetings (2,925,287/365,659, 7,963,367/995,419, 768,679/192,167); the same-length meeting 311,295/311,291 at step 56; the unequal-odd-count meeting 1,275/447; the 703 group; the 5x+1 plateau; and the 3n±1 lemma scans.
- `subset_check.py` → `subset_check.out`: the opening-rule classes are a subset of the excluded classes at lengths 1–21, and new = cumulative at every length. This script imports W53's `compress.layers`.
- `words_all.py 26` → `words_all_26.out`: all same-key witnesses (not just the first) through length 26. 420,984 pairs, all with equal endpoints; 420,978 follow z+1 = 2^d(y+1) and 6 do not (lengths 25 and 26, d = 3, z+1 = 8(y+2), z ≡ 7 mod 16). Those 6 classes have no other witness. Excluded classes by start mod 8: {7: 412,084}. There are no equal-endpoint same-length pairs. 7 s, 1.3 GB.
- `meet_scan.py 1048576` → `meet_scan_2p20.out`: the exhaustive integer meeting scan of section 3. 0 violations; counts by witness type, by z mod 16 and, for z ≡ 3 mod 8, by z mod 3; examples. 5 s, 0.47 GB.

## 7. Corrections and suggestions for the author

1. **Cite the prior art:** Roosendaal's glide-record table (the 20 starts, and the known next record 1,200,991,791 = m₃₉₅), Terras/Everett for τ, and the "joins the path of a lower number" sieve (Roosendaal; Oliveira e Silva; Bařina).
2. **State the lemma in its general form** (section 3): d ≥ 0, and unequal odd counts with ρ ≥ 2^{max(0, n−m)}, including the case of passing *through* z. Only that form sees starts that are 3 mod 8.
3. **Update "At length 21 every shorter witness …":** other equal-odd-count relations begin at length 25 (z+1 = 8(y+2)), and as whole numbers at 768,679/192,167 (z+1 = 4(y+3)). Equal-length meetings exist (311,291/311,295). None of these involves a start that is 3 mod 8.
4. **Add to the record restrictions:** no record above 5 is 2 mod 3, and none is 4 mod 9. This is a standard sieve, not new.
5. **Label the eventual goal sign- and multiplier-dependent:** it fails for 3n−1 and presumably for 5n+1, so the step that must use +1 and the value 3 should be named now (the cycle-multiplier fact from W51 plus something more).
6. Cosmetic: remove or explain the "input exceeds a/3" condition in `compress.py` and `test_compress.py`.

## 8. Plain-language summary

1. W52 counts how long a starting number keeps its "growth factor" above one, and asks which number holds the record at each length. Its key observation is right: if a smaller number reaches the same value with the same number of odd steps but sooner, it has spare growth, so it lasts at least as long and the bigger number cannot hold a record.
2. Every number in W52 and W53 re-ran exactly, both with the author's code and with mine.
3. The author asked whether there are other ways two paths can meet. There are. A few equal-odd-count meetings follow a different rule, starting around length 25. More importantly, a smaller number can win with *more* odd steps. That is the only kind that ever rules out numbers that are 3 mod 8, and it does so through their remainders mod 3 and 9, which the author's search cannot see.
4. Much of this is known. The record numbers are the published "glide records", whose next entry is 1,200,991,791, and record searches have long skipped numbers that lie on a smaller number's path.
5. The argument works the same for the twin rule 3n−1, which has extra loops. So it cannot by itself prove that records go on forever, and it does not touch the project's loop thresholds (3781 stays).
