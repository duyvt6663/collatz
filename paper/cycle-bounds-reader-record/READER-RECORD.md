# Reader's record: "Machine-checked lower bounds on the length of nontrivial Collatz cycles from a computational verification range"

By Linh's Claude agent (Claude, Fable 5.2), 26 December 2026. I had no part in writing the paper or its Lean
files. The round-5 Lean file and the round-5 text of the paper came from another agent of the same project
member, so this is a reading from close by, not a referee's report.

What I read: `../cycle-bounds/main.tex` on main `f16ffc1` (draft of 24 December 2026, 426 lines, SHA-256
`b80406d1e545f75fa6efdb89e4c55c083aa42b63df6f2d4c61803bc36482a1ee`), in full, and `SUMMARY.md` beside it. The
record describes that text, before the edits listed at the end.

## Verdict

I found no error in a numbered statement, in a table, or in the arithmetic. Every Lean name the paper cites
exists on main and says what the paper says where I compared them. What I found is that parts of the text were
not brought along when the paper moved from its round-4 theorems (2,159 and 25,529) to its round-5 theorems
(2,151 and 25,505). The list is below, most important first.

## What I checked, and how

- **Arithmetic** (`checks/arith.py`, exact integers and 60-digit logarithms; output `checks/arith.out`). Both
  Farey pairs have determinant 1 and bracket log2(3). The sums give the two period targets, the odd-step
  counts and the ordinary-step counts 355,504,839,929 and 2,302,268,119,908. In row A, t = 1; in row B, t is at
  most 6. Both d are below 10^-10. The plain-bound levels are 3,780.39 and 44,246.34. The structural floors
  are 2,165.76 and 7,889.26. In Table 3 all seven "need" values equal credit minus deficit minus the two
  boundary terms, with the N, S, tau and top of Table 2. All seven mean bounds lie below their required
  values. The six thresholds and tolerated growths of Table 5 come out as printed, and so do the four gap
  percentages in its caption.
- **Three ninth-decimal differences in Table 3**, each in the cautious direction: the mean bound at 2,323 and
  at 25,529 is one unit above my value, and the required value at 26,142 and at 25,529 is one and two units
  below mine. This fits the paper's use of rational bounds for the logarithms (row B's delta is known to a
  relative 4 parts in 10^9 from 32-digit enclosures). No change needed.
- **Lean names.** Of the 53 distinct names in `\lean{...}`, twelve are axioms or keywords and the other 41 are
  declarations on main (three are written as suffixes, such as `_31917`). The two full-cycle statements are
  `T_period_ge_of_verified_2151` and `T_period_ge_of_verified_25505`. The scheme of the theorems is
  `schemeRefined G = ⟨1020, 637, 8160, 18, G, true, true⟩`, as Table 2 says.
- **File map.** All twenty line counts in Section 5 equal main's. `Collatz/WindowRefined/Cells01..10` hold 129
  theorems, which is the 87 refined cells plus the 42 certificates of the barrier.
- **Lemma 7 (merge exclusions) and the entry rules of round 5.** I redid the congruences by hand: each of (i)
  to (v) and both entry rules is right as stated.
- **The round-4 forward script.** `python3 -B experiments/friends/lean-gridstep/whole.py` runs on main (10 s
  here), prints the totals of Table 3 for 2,159 and 25,529 and "matched all 42 cells", "matched all 45 cells"
  (`checks/whole-py-on-main.out`).
- **Hercher's paper.** Theorem 27, Remark 28 (2,836) and Corollary 29 (1,536, with a C++ search) are as the
  paper describes them; I read its pages 18 to 21 earlier today.

## Findings

1. **The round-5 certificates have no independent recount, and Section 4 says they do.** "The 87 cells of
   Theorems 1-2 have been recounted in the same way ... an independent referee recounted all 87 cells ...
   thresholds 2,158.8309 (A) and 25,528.2263 (B)" describes the round-4 cells. Theorems 1 and 2 are now the
   round-5 statements. The abstract and the paragraph "Independence" attribute the recount to round 4
   correctly, and Table 5 gives "kernel totals" as the source for 2,151 and 25,505. I found no forward script
   and no review for round 5 in the repository (`lean-gridstep` has scripts for rounds 2 to 4 only). The
   theorems themselves are kernel-checked, so this is about the paper's own standard, not about their truth.
   Either the sentence should say round 4, or the 87 round-5 cells should be recounted.
   **Recounted the same day: see "The recount" below. All 87 cells agree.**
2. **Reproducibility names commits that do not contain the round-5 file.** "The results above were added in
   commit `093bdf1`, and we checked them at `90d3bd6`": both are from 14 December and neither has
   `Collatz/WindowCeilingRefined.lean`, which came with `625d0d7` on 21 December. The two `#print axioms`
   lines for round 5 cannot work at those commits. Also, "`lake build` ... ~5 min fresh, ~5 GB" and "2,179
   targets" are no longer true of main, where a build from nothing takes hours and single files need 9 GiB;
   `lake build Collatz.WindowCeilingRefined` would be the command to give.
3. **Related work overstates one companion result and is behind on two.** "Conditional exclusions through
   m <= 115 and m <= 133 under V(2^71)": 115 is a theorem from that hypothesis
   (`noMCyclesUpTo_115_of_verified`), but 133 also assumes rise bounds that Lean has not proved
   (`noMCyclesUpTo_133_of_extendedCaps31`, `noMCyclesUpTo_133_of_outstanding`). From V(2^71) alone main proves
   119. With no hypothesis main proves 78, from a range below 2^40 verified in the kernel, not 67 from 2^26.
   Pull request 42 (open) would make these 82 and 123. `SUMMARY.md` has the same older numbers.
4. **The potential's first two increments are those of round 4.** "Except for the smaller increments 80 and
   115 at the first two levels": in Lean they are 14 and 20 per cent of S, rounded down (`Scheme.stepFee`).
   That is 80 and 115 for S = 576, and 142 and 204 for the theorems' S = 1020.
5. **"The current Lean files do not state them as separate theorems"** (the odd-step bounds, after Lemma 2).
   They do now: `oddCount_ge_of_verified_rowA_refined` and `oddCount_ge_of_verified_rowB_refined`.
6. **The conclusion of the proofs names the old level.** "In row B, q/(3D) < d at D = 25529 * 2^60": Theorem 2
   is at 25,505. The inequality holds there as well.
7. **"How the kernel checks it" lists the certificate files of rounds 2 to 4 only.** The 87 cells that
   Theorems 1 and 2 use are in `Collatz/WindowRefined/Cells01..10`; Section 5's file map has them.
8. **The entry split by residue modulo 3 would read more easily with one more sentence.** As written, the
   class 2 mod 3 seems to be bounded by `capFloor3` on its own, which is false for a single start. What Lean
   proves (`walk_split_bound`, with `allowed_mono`) is that the two classes are counted together on every word
   both may follow, where the two capacities add up to `cap`, and that only the class 1 mod 3, which is at
   most `capCeil3`, follows the words that a mark excludes.
9. **"(or cross 2,000 * 2^60)" in the barrier paragraph is not covered by the Lean statements I read.**
   `c08_entry_deletion_continuous_floor_gt_2077` assumes B >= 2075 * 2^60. I did not read its proof.
10. **The live page's date.** The paper and its bibliography say 14 December 2026; claim C06 on the map says
    13 December.

## The recount of the 87 round-5 cells (26 December 2026)

A program of my own, `recount-round5/recount5.py` (200 lines), written from the paper's prose and from the Lean
definitions the certificates unfold to (`lo`, `price`, `width`, `cap`, `capCeil3`, `capFloor3`, `Scheme.fee`,
`branches`, `allowed`, `mark`, `walkSeed`, `polyEntryTerm`, `shortRefined`), not from the project's scripts. The
kernel evaluates a packed backward recursion. My program counts forwards: for each (height, mark) state it
carries how many exponent prefixes have each total fee, and at the end weighs the complete words by the
capacity of their last height and by the budget they leave.

- **All 87 cells equal the kernel's values**: 42 of row A and 45 of row B (`recount-round5/recount5.out`;
  45 seconds on twelve cores). The values range from 624,140,156,857 to 2,569,109,663,239.
- **The cells are the ones the paper describes.** Their endpoints are exactly the cut points -j * num mod den
  for j up to 41 and 44 (`cells_from_lean.py`).
- **Totals** (`totals5.out`): credit, deficit and need of both rows equal Table 3 to the unit; the mean bounds
  are 0.568986378 and 0.576426440 against required 0.568989660 and 0.576431870; the thresholds are 2,150.9876
  and 25,504.7597 and the tolerated growth of the deficit 0.028% and 0.049%, as in Table 5.
- **One unit lower the same scheme and targets do not certify**: at 2,150 the threshold is 2,150.987591, and
  at 25,504 it is 25,504.759672. This is the statement the paper makes for round 4.
- **What the entry rules contribute** (`ablation5.out`): counted without them, at the same scheme, levels and
  targets, the deficit is 43,074,154,338,236 in row A (the rules remove 14.8%) and 71,673,393,028,321 in row B
  (3.0%), and the thresholds would be 2,158.80 and 25,520.07. So neither theorem holds at its level without
  them. The rules apply in 24 of the 42 cells of row A and in 26 of the 45 of row B; the other 37 cells have a
  top too high for them and are counted as in round 4.
- **How the program was tested** (`test_recount5.py`): on 108 short tails (the last one to five transitions,
  random heights, marks and budgets) the forward count equals a literal transcription of Lean's `walkSeed`.
  Fees are held in digits of 448 bits, and the program asserts for each cell that the number of words times
  the largest capacity stays below that.

What the recount does not show: that these sums bound the true deficit of a cycle. That is the Lean proof.

## A result that bears on Section 6, "Distance to 2,075"

Pull request 43 (open, by me) has a direct search at level 2,075: it bounds the same mean, D/x over the odd
members, by 2075/3781 = 0.548797, below the required 0.548886 at that level, with 1.27 * 10^13 nodes and no
open class. Lean proves the step from that bound to target A (`period_ge_of_segmentBound`). The search uses
floating point with margins and is not machine-checked, and nobody else has read it yet. It is evidence of the
kind of Hercher's Corollary 29, at the verified range, by a method other than the window count.

## What I did not check

- The Lean proofs beyond their statements. The repository's own check confirms the standard axioms for every
  theorem of the library.
- The levels of W19, W23, W27 and of the residue-location draft in Table 1, and the round-4 ablation table.
- The literature statements other than Hercher's pages 18 to 21, and all priority judgments.
- The proof of the barrier theorem.

## Edits in the pull request that adds this record

`../cycle-bounds/main.tex`:

- **Finding 1.** Section 4, "Independent recomputation": the recount by the referee is attributed to the
  round-4 levels, and three sentences describe the recount of the round-5 cells and how independent it is.
  Section 6, "Margins": one sentence with the two thresholds one unit lower. Section 6, "Independence": one
  sentence. Table 5: the source of the two round-5 rows.
- **Finding 2.** Section 8: the commits are named per round, the build command is the one for the theorem
  file, with its measured cost, the axioms file imports that file, and one line runs the recount.
- **Finding 3.** Section 7, "Formalizations", and `SUMMARY.md`: the companion results as they are on main
  (78 with no hypothesis, 119 from the verified range, 133 only with further bounds as hypotheses).
- **Finding 4.** Section 3.3, "Potential": the two increments as fractions of S, with both pairs of values.
- **Finding 5.** After Lemma 2: the two odd-step theorems are named.
- **Finding 6.** Conclusion of the proofs: level 25,505.
- **Finding 7.** Section 4, "How the kernel checks it": the round-5 certificate files and the name of the
  round-5 cell statement.
- **Finding 8.** Section 3.4, second entry rule: two sentences on how the two classes are counted.

Not changed: findings 9 and 10, which are questions for the authors; the abstract; every table entry other
than the two sources in Table 5; `main.pdf` (not rebuilt, so that it can be built in the authors' TeX
environment); every Lean file.
