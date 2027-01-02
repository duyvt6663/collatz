# Period 11 and the two widths of the Collatz test

[W14140 §2](https://research-crafter.com/p/collatz/docs/W14140) uses the shortcut that halves even inputs and sends odd inputs to $(3x+1)/2$. A base $u$ wins when $2^{2r}u-17$ reaches 1 and the four probes reach, miss, miss and reach respectively. Every test uses the original deadline, including the final date.

For a width $s=r-11k>0$, the probes are $3^{14k+\lfloor xs\rfloor}u$ for $x=1,1.23662,2,2.49848$. The center after $22k$ steps is exactly $2^{2s}3^{14k}u-17$. Its remaining time decreases by $22k$. The four probes still have the full budget.

## Finite results

[Collatz/PeriodEleven.lean](../../Collatz/PeriodEleven.lean) proves this change of base and the following obstructions.

* At $r=16$ the nearest admissible half width is 5. Exponent 19 must miss for the full width and hit for the other. The module checks a win in each direction at deadline 1280. It also gives two exact collision criteria for general pairs of widths.
* At $s=7l$, prescribe $u=2^{8l}V$ and write $W=3^{14(l+k)}V$. The center and the third probe arrive at $W-17$ and $W$ after $22(l+k)$ and $8l$ steps respectively. A win requires them to stay apart through a center hit.
* If $W=128j+113$, both continuations arrive at $8+9j$ after seven steps. The common state exceeds 2. The center could not have reached 1 before this meeting. A later center hit would give a timely hit at the probe that must miss. The theorem `no_win_113` therefore excludes the whole class at every deadline.

## Reproduction

Run from the repository root using the pinned Lean toolchain and Python 3.10 or later with assertions enabled. The Python programs need only the standard library.

```sh
lake build Collatz.PeriodEleven
python3 -I -B experiments/period-eleven/replay.py
python3 -I -B experiments/period-eleven/constants.py
```

`replay.py` independently checks first arrivals, both collision criteria on 50,500 width pairs, the matched states on 40 examples and the nine affine lifts. Its `ranks(r, m, w)` and `spread_ok(r, m, w)` compute the odd counts and test [W14143 (3)](https://research-crafter.com/p/collatz/docs/W14143) on a prescribed low word. They do not enumerate the high lifts or decide permanent outcomes.

`constants.py` adapts the consecutive-pair join calculation of [W14138 §5](https://research-crafter.com/p/collatz/docs/W14138) and the rational bounds in W14140. It uses the error-function series with alternating Taylor bounds, rational intervals, a Pfaffian and inclusion-exclusion. It checks the costs of strict crossings in W14143 (7), the gap bounds in (5), and the joint-count certificates in (9). The inequalities on these finite constants are separate from the probabilistic inputs.

The [written analysis in W14143](https://research-crafter.com/p/collatz/docs/W14143) is conditional on its stated inputs, including a hypothetical permanent failure. The Lean file covers the finite integer arguments. Neither the whole-octave comparison nor Collatz is settled here.

## First lead as the last deadline moves

[PeriodElevenCutoff.lean](../../Collatz/PeriodElevenCutoff.lean) keeps the original half-width test. For the full test it gives the last probe an additional deadline $D$. For each word let $b$ be its half count and $f(D)$ its full count.

1. Sort the original full winners in this word by the first date at which their last probe hits 1. Keep repeated dates.
2. Delete ranks $838b+1$ to $839b$ inclusive, stopping at the end of the list.
3. Pool the retained lists. With $B$ the sum of the half counts, the first strict lead of the upper excess over the lower deficit occurs at the date of retained arrival $838B+1$, if it exists.

The theorem `signed_total` proves the identity behind this algorithm. Theorems `lead_iff`, `comparison_iff` and `first_lead` give the integer threshold, the gain needed after any earlier date, and uniqueness of the first strict lead. The code also treats classes with no half wins.

```sh
lake build Collatz.PeriodElevenCutoff
python3 -I -B experiments/period-eleven/arrivals.py
python3 -I -B experiments/period-eleven/cutoff.py
```

`arrivals.py` implements the rank test on supplied tables and checks it on 2,304 abstract cases. Each row consists of a nonnegative integer half count and the sorted first-hit dates among full winners. `cutoff.py` checks the two numerical certificates in [W14147 §5](https://research-crafter.com/p/collatz/docs/W14147). It loads the sibling `constants.py`, bounds a Gaussian integral by an augmented Pfaffian, and uses outward-rounded Taylor coefficients with an analytic tail bound. It verifies a strict displacement in one direction and excludes the opposite direction on a larger ball at each of two cutoffs.

The predicted sign change is conditional on W14147's probabilistic inputs and a hypothetical permanent failure. Only the finite comparison is formalized in Lean. The opposing inequality at the original deadline remains open.

## Six odd counts and the late gain

[W14149](https://research-crafter.com/p/collatz/docs/W14149) studies the fraction of late full wins kept by the deletion rule. The conditional estimate reaches the requested exponential bound outside a small interval of one score. The bound over the entire population is open.

[PeriodElevenBias.lean](../../Collatz/PeriodElevenBias.lean) follows six arms in the order $a,a',b,b',z,d'$, with coefficients $(-1,2,-3,6,-3,-1)$. At a step, the score is the dot product with the next six parity bits. Switching the next low bit complements all six parities and negates that score. The module proves exact integer normalization of the path weights, rational normalization of the probabilities, and a finite inequality transferring a weighted signed count to the original gain.

```sh
lake build Collatz.PeriodElevenBias
python3 -I -B experiments/period-eleven/bias.py
python3 -I -B experiments/period-eleven/retained.py
```

- `bias.py` exposes `draw(r, rng)` for sequential sampling, `draw(r, word=w)` for exact replay and `compare_base(r, y)` for the two ordinary indicators in W14149 (15). The last test uses no biased draws. It includes the center's extra time at the original deadline.
- `retained.py` bounds the minimum cost with rational intervals and checks the score range and two displacement profiles. The limit arguments in W14149 use additional inputs and are outside the Lean and Python checks.

Both commands use the standard library. Keep `replay.py`, `constants.py` and `cutoff.py` alongside these scripts.

## Moving only the last full exponent

[W14153](https://research-crafter.com/p/collatz/docs/W14153) compares the original full count with the count obtained by decreasing the last exponent, leaving the half count and the deadline unchanged. The two shifts are $1/40000000$ and $101/1000000$ in units of $r$, applied before rounding in the ordinary test. The second shift is also used on the high quotient of each low word, with the rounding specified in §6.

[PeriodElevenWindow.lean](../../Collatz/PeriodElevenWindow.lean) proves the pair of child lifts after a common low prefix, both directions of the finite sum identity, its error bound, and sufficient inequalities for counts and positive excesses. The progression estimates, simultaneous approximation and probability limits use separate inputs listed in the document.

```sh
lake build Collatz.PeriodElevenWindow
python3 -I -B experiments/period-eleven/window.py
```

`classify(r, y, delta)` computes both original indicators, the displaced full indicator and both directions of change. `sibling_sum` evaluates (5) on small intervals with a replay budget. `certificates` and `certify_roll_back` use rational bounds for the ratios and the uniform estimate on the ball in §6. The two sufficient tests share a factor of one third and use different populations. The global estimates remain open.

## Floors along a single moving trajectory

[W14183](https://research-crafter.com/p/collatz/docs/W14183) evaluates the normalized sum in W14153 (11) under the stated failure and probability hypotheses. Its conditional rate is $18769/750000000000000$, which falls short of the rate requested for C118. In particular the sum includes low words with zero retained gain.

[The written argument](Moving.md) also proves a simultaneous estimate conditional on the pair bound N3330. It covers all launch dates in a moving time window. In the application, two separate families would have opposite permanent outcomes. That would force disagreements across disjoint rows of integers with three possible shifts. The upper bound ruling this out remains open.

```sh
lake build Collatz.PeriodElevenMoving
python3 -I -B experiments/period-eleven/moving.py
```

[The Lean module](../../Collatz/PeriodElevenMoving.lean) proves the finite floor lift, count transfer, odd-child crossing and signed permutation identity. The probability estimates are outside its scope. The script checks the rational enclosures and lift updates, then tests the signed sum on artificial interior labels. It uses the earlier scripts in this directory and the Python standard library.

## Finite parity bias at the fourth prefix

[Binary.md](Binary.md) follows [W15904 §7](https://research-crafter.com/p/collatz/docs/W15904). It keeps the sampling weights of the five-prefix test and gives a finite comparison using earlier endpoints. Equation (10) holds for any sequence of probabilities. The numerical limit for rare prefixes requires the permanent failure and distributional premises listed in the note. The untrimmed upper remains open.

Run `lake build Collatz.PeriodElevenBinary` and `python3 -I -B experiments/period-eleven/binary.py` for the [finite proof](../../Collatz/PeriodElevenBinary.lean) and [rational checks](binary.py). The map copy is [W15936](https://research-crafter.com/p/collatz/docs/W15936).

## Exact triples and reversals in the moving rows

[W14406](https://research-crafter.com/p/collatz/docs/W14406) continues W14183 §6. [The argument](Rows.md) separates exact triples from the two shifted images. For the conditional population, one block of levels supplies exact triples in every shorter normalized class over a common window. A separate calculation using N3169 predicts more than 2.61 positive and 1.61 negative changes per date-residue path on average. N3169 is still unreviewed. The opposing upper and universal convergence remain open.

```sh
lake build Collatz.PeriodElevenRows
python3 -I -B experiments/period-eleven/rows.py
```

[The Lean module](../../Collatz/PeriodElevenRows.lean) checks the two child gaps, the gain in both signed counts, the total gap and the finite crossing and row identities. The Python replay tracks integer multiplicities to depth 400, freezing discarded branches at their current contributions to give a lower bound. The asymptotic arguments remain written proofs for independent review.

## One rank cut and a finite test on nested binary prefixes

[W15904](https://research-crafter.com/p/collatz/docs/W15904) follows W15875 §9.3. The [written proof](Single.md) bounds the conditional frequency between 2.63873135 and 2.642761 per million full winners. The lower bound survives requiring every original entry to meet its assigned probe at a common deadline. On that subset there is a quantitative distance law for the nearest permanent failure and two descending sequences of intervals with opposite outcomes.

```sh
lake build Collatz.PeriodElevenSingle
python3 -I -B experiments/period-eleven/single.py
```

[Lean](../../Collatz/PeriodElevenSingle.lean) checks the deterministic lemmas listed in §9. The replay checks rational comparisons and finite examples. The limit arguments require the stated inputs, including a hypothetical permanent failure and C116. Section 8 additionally uses N3169. The binary parity upper, the requested two-per-million bound and C22 are open.

## Coverage and localization of unshifted reversals

[W14439](https://research-crafter.com/p/collatz/docs/W14439) addresses W14406 §8 at the shrinking width. The [written argument](Reversals.md) bounds the conditional frequency of even one unshifted reversal by 402.642506 per million full winners. On the last 100.337/101 of the asymptotic level span the bound is 399.999745 per million. Both use the original denominator. The target of 400 per million for the entire span stays open.

Under the additional signed comparison including the unreviewed N3169, the frequency of more than 0.537 Q reversals in one short interval has the same limit as that of even one reversal over the whole span. The stated implications assume a permanent failure and the indicated meeting, probability and positivity inputs.

```sh
lake build Collatz.PeriodElevenReversals
python3 -I -B experiments/period-eleven/reversals.py
```

[The Lean module](../../Collatz/PeriodElevenReversals.lean) bounds the sum of stopped products of adjacent gaps over all binary lifts. The replay compares direct lifts with the recursion on 1,728 examples and checks rational inequalities using constants.py. Neither check certifies the analytic arguments.

## Shared outcomes on neighboring runs

[W15875](https://research-crafter.com/p/collatz/docs/W15875) follows W15807 §7.1. The [proof and scope](Shared.md) separate an exact obstruction from the conditional limiting laws. In an 824-start strip three full tests can pass at age 1920. Shortening each by two levels at each end restricts simultaneous passes to two. All 824 starts have merged by age 8118.

```sh
lake build Collatz.PeriodElevenShared
python3 -I -B experiments/period-eleven/shared.py
python3 -I -B experiments/period-eleven/shared_lowword.py
python3 -I -B experiments/period-eleven/rows.py
```

[Lean](../../Collatz/PeriodElevenShared.lean) checks the finite counting and comparison lemmas. Two integer replays check the example. The growing-row results use existing merger estimates. Sections 4–6 additionally assume the unreviewed N3169. Section 9 uses the failure and fixed-list premises of W14439, including the open C116. Its main surviving case is one change from permanent failure to hit. C22 remains open.

## The initial strip on a single date

[W14472](https://research-crafter.com/p/collatz/docs/W14472) follows W14439 §8. The [written argument](Strip.md) predicts a sum of separated binomial profiles for the unshifted reversal counts. The error in total absolute count divided by M tends to zero in probability. It uses the pair and progression estimates, including the unreviewed N3169. With the further failure and probability premises, one can replace the count across all dates by a test on date zero in a run of at most $\lfloor 10\sqrt P\rfloor+1$ consecutive levels, keeping the original suffix exclusion and full denominator. The opposing upper of two per million remains open.

```sh
lake build Collatz.PeriodElevenStrip
python3 -I -B experiments/period-eleven/strip.py
python3 -I -B experiments/period-eleven/rows.py
```

[The Lean module](../../Collatz/PeriodElevenStrip.lean) proves the finite ordered-list inequality, deletion and sign identities and a telescoping convolution rule. The Python checks include integer replays and the strict binomial mass comparison. The earlier rows.py supplies the depth-400 lower certificate. The limit arguments remain subject to independent review.

## Common outcomes at different ages

[W15807](https://research-crafter.com/p/collatz/docs/W15807) follows [W15715 §6.3](https://research-crafter.com/p/collatz/docs/W15715). In the [written argument](Genuine.md), §7 gives two explicit strips with 11 and 10 formal reversals. They share a state at ages 901 and 824. At least one must have at most eight genuine reversals. The obstruction extends to infinitely many parameter pairs at width 16.

```sh
lake build Collatz.PeriodElevenGenuine
python3 -I -B experiments/period-eleven/genuine.py
```

[Lean](../../Collatz/PeriodElevenGenuine.lean) proves finite transport and comparison lemmas, including the two-strip bound from the directional counts. The replay verifies the counts and lifted examples. The separate asymptotic comparisons in §2 use W15609 and those in §§3–6 assume the unreviewed N3169 estimate. C22 remains open.

## The stopped count on one sequence of integers

[Stopped.md](Stopped.md) follows [W15936 §6](https://research-crafter.com/p/collatz/docs/W15936). It compares the weighted count with actual hits on one list of powers of three and derives a necessary packing of synchronized intervals if the proposed upper fails persistently and the retained mass stays bounded below. The upper is open. The written arguments and their inputs are in [W16124](https://research-crafter.com/p/collatz/docs/W16124).

Run `lake build Collatz.PeriodElevenStopped` and `python3 -I -B experiments/period-eleven/stopped.py` for the [finite inequalities](../../Collatz/PeriodElevenStopped.lean) and [exact checks](stopped.py).

## Permanent endpoints of short runs

[W15245](https://research-crafter.com/p/collatz/docs/W15245) and the [written proof](Zero.md) give a sufficient test for C22 using the permanent side of the date-zero pattern. The test measures how many distinct endpoints must occur below one smaller cutoff. Its height restriction leaves the asymptotic frequency question open.

At the actual high centers, coincident endpoints in one row force equal multipliers even for different dates. Section 7 uses this to retain disjoint pairs of opposite outcomes and to extract a common rule of the form $w=\lfloor\lambda z\rfloor+b$. No claim of a two-per-million upper or universal convergence is made.

```sh
lake build Collatz.PeriodElevenZero
python3 -I -B experiments/period-eleven/zero.py
```

[The Lean module](../../Collatz/PeriodElevenZero.lean) checks the finite inequalities. The replay covers the integer constants, translated stops and unequal-date separation on high paired examples. It does not classify any finite miss as permanent. The limit estimates are written arguments for independent review. The optional extra estimates using N3330 retain its review status.

## Counting families across the strip

[W15715](https://research-crafter.com/p/collatz/docs/W15715) addresses the compatible families in [W15651 §8](https://research-crafter.com/p/collatz/docs/W15651). The [argument](Global.md) counts ordered destinations at the initial date on arbitrary rows. Under the uniform lift law every short run uses at most one ordered pair at a later common time, with high probability. A single threshold can still support the required number of formal reversals through half time. Its labels are temporary. The proof of C22 still requires information about the eventual outcomes or a transfer to a winning height.

```sh
lake build Collatz.PeriodElevenGlobal
python3 -I -B experiments/period-eleven/global.py
python3 -I -B experiments/period-eleven/rows.py
```

[Lean](../../Collatz/PeriodElevenGlobal.lean) checks finite counting, localization and signed inequalities. The new replay includes two examples with 336 starts each and the existing rows program supplies the depth-400 arithmetic certificate. The probability estimates and limiting arguments are written proofs for review.

## Two rules on the same inputs

[W15609](https://research-crafter.com/p/collatz/docs/W15609) continues [W15245 §7](https://research-crafter.com/p/collatz/docs/W15245). The [argument](Common.md) uses the binary residue classes that can still give a reversal. Each of many classes fixes both early histories and carries a positive share of its lifts. For one final rule per class the lower bound on disjoint pairs gains a factor of $\sqrt P$. The residue modulus changes to the next power of two above the span bound. The group selected at one residue need not be disjoint from the groups at other residues.

```sh
lake build Collatz.PeriodElevenCommon
python3 -I -B experiments/period-eleven/common.py
```

[The Lean module](../../Collatz/PeriodElevenCommon.lean) checks the finite selections, affine progressions, the injectivity implication and the unequal-date lift. The replay tests finite cases without assigning permanent outcomes. The argument uses W15245 and gives a derivation of N3330's merger estimate. The analytic claims are for independent review. The count at the last stop is a necessary lower bound under the short-run hypothesis. The opposing upper and C22 are open.

## Joint restrictions on neighboring families

[W15651](https://research-crafter.com/p/collatz/docs/W15651) compares trajectories at their actual locations using the W15609 merger estimate. [The proof](Joint.md) gives two common destinations and entire intervals excluding a second reversal. The case of many well-separated compatible families remains open.

```sh
lake build Collatz.PeriodElevenJoint
python3 -I -B experiments/period-eleven/joint.py
```

[The Lean module](../../Collatz/PeriodElevenJoint.lean) checks the finite gap, rank-cut, recursion and label arguments. The probability and asymptotic estimates are written proofs. The small example has two successful destinations.

## Nearby repetitions and their later meetings

[W15612](https://research-crafter.com/p/collatz/docs/W15612) follows [W15609 §5](https://research-crafter.com/p/collatz/docs/W15609). The [written argument](Repeat.md) extends the parity comparison to the final stops, counts exact shifts on 32 related inputs and gives a later threshold where large families have to merge separately on each side. The eight-input example illustrates this with two successful destinations, 14 and 49. The opposite-outcome upper and C22 remain open.

```sh
lake build Collatz.PeriodElevenRepeat
python3 -I -B experiments/period-eleven/repeat.py
```

[The Lean module](../../Collatz/PeriodElevenRepeat.lean) checks the finite shift inequality, equal increments, the unequal-date parity lift, collapse and the residual rank comparison. The replay checks finite arithmetic, including all first crossings in the example. The asymptotic arguments are written proofs for independent review.

## Simultaneous inverse populations

[W15616](https://research-crafter.com/p/collatz/docs/W15616) follows W15612 §7 (14). [The note](Inverse.md) separates the cases of a freely translated family and the prescribed rows. In the finite example three pairs of starts have first arrivals at 52 on the left and 309 on the right. Both sides reach 1.

```sh
lake build Collatz.PeriodElevenInverse
python3 -I -B experiments/period-eleven/inverse.py
```

[The Lean module](../../Collatz/PeriodElevenInverse.lean) proves that a common translation preserves the two records and checks the exact transfer from a successful $v$ and a permanent $3^{m+1}v-1$ given those labels. The completion result assumes the interval hypothesis of §6. The nested counts and common-cutoff comparison are written arguments with the premises stated in §§7–8. The stronger exponent uses W10652 (2). The upper on the prescribed rows and C22 remain open.
