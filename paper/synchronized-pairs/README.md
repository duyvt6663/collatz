# Synchronized pairs in the Collatz map

Duy Khanh Le, Tu Phan Manh Nguyen, Khanh Linh Nguyen, Hai Nam Duong

Correspondence to Duy Khanh Le at [duyvt6663@gmail.com](mailto:duyvt6663@gmail.com).

Version 1.0, review candidate 3, 23 December 2026

[Full paper](main.pdf) · [TeX source](main.tex) · [Review checklist](REVIEW.md) · [Computational guide](ancillary.md)

The proposed submission is the complete paper, with 125 pages and 15 figures. It awaits independent mathematical review and approval from all four authors. It has not been submitted.

## Reading guide

Take two positive integers and apply the same Collatz rule to each for three steps. The paths from 12 and 13 both end at 5. Each path uses the odd rule once. We say that two paths **synchronize** if their values and their numbers of odd steps agree at the same time. [Figure 1](main.pdf#page=5) shows the two paths, and [Figure 2](main.pdf#page=6) shows how to count all such ordered pairs in a small interval.

A **starting integer** is the input before any step. An **odd step** is a step whose input is odd. A **time** counts completed steps. [Page 4](main.pdf#page=4) defines the labels, weights and cutoffs used to compare a whole population.

| Part | Question | Where to look |
|---|---|---|
| I | What would a sufficient bound for convergence say? | [Introduction](main.pdf#page=5) and [Corollary 2.2](main.pdf#page=10) |
| II | What does a meeting require of the two paths? | [The population](main.pdf#page=9), [initial gaps and correction](main.pdf#page=11), [first meetings](main.pdf#page=13) and [possible partners](main.pdf#page=17) |
| II | Can the same integers supply several comparisons? | [The allocation problem](main.pdf#page=33), [starting residues](main.pdf#page=38), [a complete group of 638 integers](main.pdf#page=44) and [the condition for a uniform improvement](main.pdf#page=48) |
| III | What happens if some integers are removed or the cutoff changes? | [Fixed deletions](main.pdf#page=51), [short parity sequences](main.pdf#page=61), [two cutoffs](main.pdf#page=66) and [a local obstruction](main.pdf#page=73) |
| III | Can a single selection keep its residue bias and enough partners? | [Theorem 23.1](main.pdf#page=77), [two examples](main.pdf#page=78) and [Problem 23.5](main.pdf#page=80) |
| III | What can we learn from the initial steps of each trajectory? | [Smaller cutoffs](main.pdf#page=81), [early growth](main.pdf#page=92), [observed mergers](main.pdf#page=103) and [repeated growth on both paths](main.pdf#page=115) |
| IV | What further estimate would imply convergence? | [Open questions](main.pdf#page=119) |
| Appendices | How are short intervals measured and the computations reproduced? | [Appendix A](main.pdf#page=120) and [Appendix B](main.pdf#page=123) |

For the main finite example, see [Figures 7 and 8](main.pdf#page=45). Two tests considered separately allow 7,817 and 6,265 units of weight. With both tests imposed on the same integers, the maximum is 4,556. To use such a reduction in a proof of convergence, one still needs to control the fraction of the full squared count affected at arbitrarily late times.

The [14-page reading copy](preprint.pdf) and [its source](preprint.tex) focus on persistence of residue bias. Only the full paper goes into the submission archive. All section references below refer to the full paper.

## Test the joint inequality

For a selection of images, $m$ measures the original pairs whose second member supplies a selected image. The fraction $p$ counts all original pairs in labels where at least one image was selected. Theorem 23.1 gives

$$
m\le d+\sqrt{pJ}.
$$

Here $d$ allows for weight lost on the selected images, and $J$ bounds their surviving pair weight divided by $C$. The weight of an integer depends on the original groups at all earlier times. Taking a subset for a later test never changes those denominators.

- At $t=17$, $X=67$, restricting the possible partners lowers the upper bound on the selected pair weight from $7748/1089$ to $6692/1089$. The latter equals the observed value.
- At $t=72$, $X=199$, the early group containing 293 has zero quota. That fact raises the lower bound on the same selection from $25/121$ to the exact $256/121$.
- At $t=28$, $V=501$, two labels merge in the last step. Theorem 23.3 gives $650\le656$. Omitting the correction term would require $699\le656$.

Run these commands locally with Python 3.9 or newer.

```sh
python3 -B framework.py
python3 -B framework.py --sample 17 67
python3 -B framework.py --sample 72 199 --test 3/8
python3 -B framework.py --sample 38 4882 --test twelve
python3 -I -B certify.py --sample 17 67 --height 3
python3 -B -m unittest -q test_framework
make check
make bundle
```

The sample output uses **integer or rational numerators**. The [computational guide](ancillary.md) explains the fields. In `certify.py`, divide `m`, `s`, `support` and `inner` in `totals` by `C`. The per-label counts are $E,F,L,W,G$. The entry `W` in `totals` is the sum of squares of the upper bounds $U$. The sample command makes no claim of maximality.

`make bundle` builds `main.pdf` and `.build/synchronized-pairs-source.zip`. The ZIP has one TeX document at its root, plus the source of the checks in `anc/`. Use `make short-bundle` only to reproduce the smaller reading copy. Both builds require pdfLaTeX.

[Example program](pairs.py) · [Verification](verify.py) · [Inverse groups](mergers.py) · [Visit tests](visits.py) · [Uniform loss](transfer.py) · [Signed comparisons](trits.py) · [Cutoff counts](gaps.py) · [Two heights](certify.py)

## What bounds would imply convergence?

Corollary 2.2 gives a sufficient condition for convergence. At a deadline $t$, count ordered pairs of starting integers that have the same endpoint and odd count and are still outside the trivial cycle. Include equal starting integers. Choose the least cutoff $X$ maximizing this count divided by $X^3$. Write $C$ for the count at $X$, $N$ for the number of marked starting integers there, and $M=C/N$.

Section 2 assigns weights to starting integers in a slightly larger interval. A group has positive quota only if more than 34% of its members belong to the specified residue class within the cutoff. A starting integer that loses all its weight cannot regain it. Let $R$ be the total final weight of the synchronized ordered pairs.

If $R\le 0.0009C$ at arbitrarily large deadlines, every positive starting integer reaches $1$. A counterexample would force $R>0.0009C$ at every sufficiently large deadline. **Problem 10.4 asks whether the upper bound holds often enough.** That remains open. The same argument covers nontrivial cycles and escape.

## A test using twelve parity words

[Section 20](main.pdf#page=61) gives a new sufficient condition at the same cubic maximum. Take the second list for each marked label at time $t$ by removing one step and one odd count. Keep its original cutoff $Y=\lfloor(3X+1)/2\rfloor$. Write $e_0$ for the initial even run and $e_1$ for the one after the first odd step.

**Select the words ending at the second odd step with $\lfloor e_0/2\rfloor+\lfloor e_1/2\rfloor<2$.** There are twelve words of length at most six. Score each selected integer by its indicator of residue two modulo three minus 0.34. Multiply each list's signed sum by the original multiplicity of its label. Divide the total by $C$ to obtain (20.2).

An upper bound of **0.00288** at arbitrarily late deadlines would imply convergence. The lower bound under survival follows by charging every omitted class of related words to its least integer, a multiple of 16. Proposition 20.2 reduces that charge further using the binary digits of the cutoff. The full terminal labels, the maximizing property and the late deadlines are essential. The finite words alone do not decide the upper bound.

Theorem 20.3 gives two more targets. Count the selected integers in residue two whose share in **every** later parity cell stays above 0.34, beginning at the second odd step. Use the original list in every denominator. After odd step $i\ge2$, require fewer than $2\cdot3^{i-1}$ consecutive even steps through the list's deadline. Write $G_\lambda$ for the count passing both requirements. Either $\sum u_\lambda G_\lambda\le0.000777C$ or $\sum G_\lambda^2\le0.000000603729C$ at arbitrarily late deadlines would also suffice. These are open problems.

### Test two upper bounds together

[Theorem 20.6 and Corollary 20.7](main.pdf#page=65) quantify the trade-off between the surviving mass and the number of original pairs in labels that support it. Use the same cubic maximum and the twelve words for both quantities.

- **Mass** $m=\sum_\lambda u_\lambda G_\lambda/C$ counts ordered pairs whose second parent passes both tests, divided by $C$.
- **Support** $p=\sum_{G_\lambda>0}u_\lambda^2/C$ counts every original pair in a label with at least one passing parent, divided by $C$. A label containing 100 starting integers contributes 10,000 to this numerator even if only one passes.

A permanent miss would force the following strict lower bounds at all sufficiently late deadlines. If the surviving mass is close to its minimum, the passing starting integers must occur across most of the original squared weight.

| Upper bound on mass | Required support exceeds |
|---:|---:|
| 0.00077724 | 98.713% |
| 0.000778 | 20.764% |
| 0.0008 | 0.919% |
| 1 | 0.115975% |

```sh
python3 -B gaps.py --coverage .000778 .20
python3 -B gaps.py --coverage .000778 .21 --json
python3 -B gaps.py --sample 72 199 1 2 .34 --json
```

The arguments to `--coverage` are upper bounds on $m$ and $p$ as fractions. The first pair would exclude a counterexample if proved together at arbitrarily late deadlines. For the second pair the two bounds allow enough weight in the relaxed model. The constant-share example on page 57 proves sharpness for arbitrary weights. Whether actual trajectories can realize those shares is open.

For a **finite cutoff with arrivals**, (20.8) uses only counts at earlier times to give a lower bound for each label. In the third command all marked starting integers enter the trivial cycle within seven more steps. Earlier counts force at least 11 ordered pairs, 5 pairs with both parents passing and support of at least 25/28. The observed counts are 21, 16 and 28/28. In the JSON output `forced_support` and `actual_support` are numerators. Divide by `square` to obtain fractions. No maximizing property is needed for this finite check.

### Check a height cutoff

A gap class fixes the label and all the even runs $e_i$ with $i>r$, keeping the runs $e_0,\ldots,e_r$ modulo the periods in (19.1). Theorem 19.2 shows that **once at least 52 members of one class remain at or below a cutoff, at most 19/54 lie in any one residue**. This is slightly below the cubic fraction $0.35188096\ldots$. The result applies separately to each class. A large label can contain many small classes. Removing arbitrary integers or restricting to a later parity cell can destroy the bound.

```sh
python3 -B gaps.py --example
python3 -B gaps.py --member 107374182400 35 2 110714712320
python3 -B gaps.py --member 107374182400 35 2 110714712404
python3 -B gaps.py --bound 3/2 1 2 .34
python3 -B gaps.py --bound 23/16 2 7 .35217
python3 -B gaps.py --sample 9 200 1 2 .34 --json
python3 -B gaps.py --certificate
```

- `--member START TIME R UPPER` finds the class of a single known member. It computes counts by whole blocks, without enumerating the full inverse list. The two cutoffs above give 18 favorable members out of 51 and 19 out of 54. With `--low L` the interval count is a difference of prefixes. Check `prefix_cap_applies` before using the fraction bound.
- `--bound S R K C` uses exponent $2s$ in the maximum, rank $r$, gap budget $K$ and threshold $c$. The last argument is the fraction, distinct from the pair count $C$. It assumes $X\ge2^{20}$, sufficient word length and the survival hypotheses of §20. A change of exponent can change the maximizing population. The report gives the number of words, the signed lower bound, the cost of long later runs, and the surviving ordered and squared masses as fractions of the original square.
- `--sample TIME X R K C` enumerates a small fixed cutoff and reports **unnormalized** counts. At time 9 and cutoff 200 the original square is 449. The prefix test retains 149 ordered pairs. Removing the six partners of 227 leaves 143. The squared count of the surviving choices is 87. This sample has arrivals and makes no maximizing claim.
- `--certificate` checks 131,124 abstract prefixes and the six conditional numerical estimates. Use `--json` for the rational bounds. The command keeps `needs_transfer` because the opposing upper bound at arbitrarily late deadlines remains open.

## What can frequent high trit fractions prove?

Start with [trits.py](trits.py) or the constraint engine's `trits` command. A trit is a base-three digit. Inverting an odd step keeps the current integers congruent to 2 modulo 3. The counts $n_0,\ldots,n_a$ give the sizes before testing and after each successive odd test. Each step contributes $(3n_j-n_{j-1})/2$ to the unweighted signed sum.

**Keep the same deletion throughout a word.** In the group $(7,3,1)$ every fixed deletion of at most one rival leaves a step with fraction above 0.3522. Changing the deletion between tests can eliminate both steps. Theorem 17.1 turns a lower bound after deletions into an absolute surplus before deletion. Proposition 17.2 gives the exact minimum over fixed sets of singletons. If whole groups may be deleted, this minimum tests only the singleton choices.

**Check whether the requested weights cancel.** With prices $1,3,9,\ldots$, equation (17.6) gives $(3^a n_a-n_0)/2$. No intermediate count remains. With any other nonnegative prices Theorem 17.3 gives the sharp range from endpoint counts. Requiring every step except one to stay high after every deletion leaves both endpoints of this range attainable in the abstract model. For the actual group of 53 starting integers, the integer span lowers the unit-price upper bound from $271/2$ to $169/2$. The actual signed sum is $-1/2$.

```sh
python3 -B trits.py --example
python3 -B trits.py --counts 7 3 1 --remove 1 --q .3522
python3 -B trits.py --group 17 11 5 4425 6 --prices 1 1 1 1 --json
python3 -B trits.py --shift 62 31 3
python3 -B trits.py --certificate
```

Use `--group T Z B X H` for the complete group with endpoint $Z$ and odd count $B$ at time $T$. Its distinguished point is the image of $X$ after $H$ steps. The command checks the inversions directly, records one minimizing deletion, and uses the exact span of the enumerated group. The default prices are geometric. With `--counts` the supplied profile has no verified arithmetic origin.

Use `--shift T X H` for a small deadline, cutoff and depth. It enumerates every occurrence of each shift, reconstructs it by following the later parities, and checks (18.3) and (18.6). It assumes no maximizing property of $X$. Both this and `--group` can take exponential time. In the depth-three example the inner sum contributes $11/26$ and the outer sum $1/2$, even though the excess from the child radii in (18.3) vanishes. For depth 500, `--certificate` counts word types, rounds leaf contributions upwards and checks first descents through $2^{20}$.

## Test a signed comparison

Corollary 18.2 proves convergence if the signed average (18.2) is at most **0.15749** at arbitrarily late cubic maxima. The average includes negative contributions, and the mass in it can exceed one. Problem 18.6 remains open.

1. Identify the target masses on the integers **at the instant their residues are tested**. For a statement about an individual shift or label, keep that restriction on both sides. With a second population use repeated `--match STATE TARGET PROXY` to check the signed cost of changing masses and the best common scale from (18.8).
2. For several bounds give `--target STATE MASS` and `--support NAME STATE MASS` entries. Each `--bound NAME DEMAND PRICE` supplies a lower bound on mass outside residue two and a nonnegative multiplier in (18.9). The program checks each demand against the given integers. It sums the loads at a state before subtracting the excess. Supply one optional `--witness STATE FRACTION` per state to bound what any choice of prices could achieve.
3. Record both bounds on the required outside mass. A witness below the target proves the chosen inequalities insufficient even when the actual indicators would pass. A fractional witness only tests those inequalities. It need not give the true residue pattern. The report keeps `needs_transfer` because it does not prove the target masses, hypotheses or late deadlines.

```sh
python3 -B trits.py --match 2 1 2 --match 3 2 1
python3 -B trits.py --target 2 1/10 --target 3 9/20 --target 6 9/20 \
  --support all 2 1 --support all 3 1 --support all 6 1 --bound all 2 1/10 \
  --support part 3 1 --support part 6 1 --bound part 1 7/20 \
  --witness 2 1 --witness 3 1/2 --witness 6 1/2 --json
```

The second command uses §18.4 with the smaller demand equal to 1. The exact lower bound on outside mass is $11/20$, below the required $84251/150000$. The signed upper bound is $7/40$. Run `--example` to check the first demand that suffices, $54251/52500$. These masses are illustrative.

### How many original pairs do selected offsets cover?

The residue average in a signed comparison can conceal many individual offsets above the test price. [The finite example in §5 of W4985](https://research-crafter.com/p/collatz/docs/W4985) uses the full positive inverse list reaching 20 in 29 steps with nine odd departures. Of its 1,265 starts, 421 are congruent to two modulo three. Count both orders and exclude equal starts. This gives 176,820 pairs of favorable starts.

Write $C_j$ for the whole list reaching 20 in 27 steps with $j$ odd departures. For $x\in C_8$ and $y\in C_{8-k}$ fix $b=y-3^k x$. Let $N$ count the pairs on this line and $f$ count those with $x\equiv2\bmod3$. For both ranks the fraction obtained by pooling each residue of $b$ modulo $3^{k+1}$ stays below $0.35335$. Separately keep lines with $b\ne0$, $b\equiv2k\bmod3^{k+1}$, $N\ge10$ and $f>0.35335N$.

| $k$ | Largest pooled fraction | Kept lines | Still above after one deletion | Sum of $(3f-N)/2$ | Original pairs with these lags | Original pairs from the specified lifts |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | $74250/224125$ | 3,060 | 1,806 | 6,249 | 11,364 | 2,478 |
| 1 | $29160/83335$ | 439 | 259 | 894 | 1,476 | 279 |

The deletion test removes at most one rival per line. The signed sum uses unit prices before deletion. A favorable pair lifts by the forward word $01$ on the left and $01$ or $11$ on the right, respectively. The difference of the two lifted starts is $(4b+k)/3^{k+1}$. The two sets of differences are disjoint modulo four. Only 12,840 original pairs have one of those differences, and 2,757 actually give a retained pair under the stated words. The test uses unit counts without a height cutoff. It makes no claim about other lifts, maximality, or the late signed average in Problem 18.6.

```sh
python3 -B -m unittest test_trits.TritTest.test_selected_intercept_coverage
```

### Can a selection of fractional shifts change the sign for one fixed pair?

[The calculation in W5007 §5](https://research-crafter.com/p/collatz/docs/W5007) tests the same selection issue on one ordered pair of positive integers. The starts $65604,66968$ have difference $1364$. Their state and odd count at date $16$ are $(731,6)$ and $(746,6)$. The two paths have distinct labels throughout. Count each common rational shift $t$ once if both shifted starts are positive, the reduced denominator is a power of three and the two labels at date $16$ are preserved. There is no height cutoff. On odd denominators the parity is that of the numerator.

Of $935$ shifts, keep those with denominator at least $81$. At rank six compare the number already present by rank five to the total. To select intervals use the three shifts $1216/81,1312/81,1024/81$. For each shift both paths first regain their respective original labels at date $12$. Keep every integer part whose fractional part lies in $[d/81,(d+1)/81)$ for $d=1,16,52$. Each interval contains three of each trit among the nine possible numerator residues at denominator $729$.

| Shifts kept | Denominator $81$ | $243$ | $729$ | Rank-five share at rank six |
|---|---:|---:|---:|---:|
| Three intervals | 12 | 1 | 20 | $13/33$ |
| All above the same cutoff | 134 | 78 | 591 | $212/803$ |

Only the first row exceeds $0.36575$. Equal numbers of candidate residues per trit do not preserve the signed comparison after the label tests. This finite example concerns the auxiliary translation counts at one rank. It gives no uniform saving for Problem 18.6.

```sh
python3 -B -m unittest test_trits.TritTest.test_fixed_lag_window_sign
```

## Which starting integers can supply several visits?

Sections 14–16 use the complete inverse group of 638 starting integers in §12.2. A visit by $x$ at time $i$ can require mass from starting integers with its exact state, odd count and low $k$ binary digits. Denote that mass by $s_i^k(x)$. A budget $L_k$ limits the sum of $Q_i(x)/s_i^k(x)$ over all departures, where $Q_i=2^i/3^{J_i}$. The maxima below use integer units and illustrative budgets. The endpoint reaches 1.

| Required budgets | After testing paths separately | Exact maximum with one allocation |
|---|---:|---:|
| One bit, 22 | 7,817 | 7,817 |
| Two bits, 24 | 7,138 | 6,265 |
| Both | 7,138 | 4,556 |

**A test that looks redundant can become decisive after exclusions.** The last two rows leave exactly the same 34 starting integers at first. At time 33, starting integers 58913 and 58919 would need 113 and 381 units from disjoint residue classes in a group with only 450. One must go. Removing either one initially leaves 7,138 units possible. Repeat the path tests on each alternative. In the alternative omitting 58919, all five possible suppliers of at least 178 units needed by 57485 from the opposite next bit disappear. This is where the one-bit restriction takes effect.

Theorem 14.3 shows why counting all possible splits of the residues misses the loss. On these same 34 starting integers those count inequalities permit 7,138 units. The upper bound in §16 uses the identities of the excluded starting integers. Neither the percentage saved nor the budgets transfer to the full population without further proof.

### How to test a proposed restriction

1. Record the original group, the allowed starting integers, the time, the initial digits and any interval of starting values. Keep the capacity of each original group unchanged when removing leaves.
2. State what must be shared. If a unit can be used again, two requests can count their intersection twice. For separate portions assigned within one family, count that intersection once. A different time alone gives no disjointness. Theorem 15.1 gives the exact test for fixed requests and real masses.
3. Evaluate each condition by itself and together with the others. For a starting integer under pressure, use (14.3) for its own residue and (14.5) for the opposite next bit. Test the resulting demands against the capacity of the same starting integers using (15.2).
4. When two starting integers cannot coexist, remove each in turn and recompute both budgets until nothing changes. Keep the larger upper bound. Report the surviving sets, the loss in each alternative and an allocation if the upper bound is attained.
5. For the convergence question, sum the remaining masses within each label before squaring. Include discarded mass in (11.5). Equation (16.1) states the required saving. Problem 16.2 remains open.


## Review a proposed saving

Before relying on a finite improvement, run [saving.py](saving.py) or the constraint engine's `saving` command. Include the replay and its three results in the handoff.

1. **Budget sensitivity.** Report the loss at the trial budgets and the loss guaranteed over the range the argument permits. State why those budgets hold for the intended starting integers.
2. **Coverage.** Include the unchanged groups. Report the fraction of the old squared weight that improves and compare it with the required fraction at the same threshold.
3. **One common allocation.** Test how much mass can still pass at the largest budgets. Supply the allocation or state which check is missing. Include the slack in the old bound.

```sh
python3 -B saving.py --example
python3 -B saving.py --group 41 11 18 --group 41 23 18 \
  --test 1 22 --test 2 24 --relax 1.01 --baseline .0005 --discard 0 --json
python3 -B saving.py --part A 6265 4556 6164 6164 --part B 752 752 752 752 \
  --baseline .0005 --discard 0
```

These examples use two labels and hypothetical scale bounds. Including the second label leaves 46.45% of the old square saved at the trial budgets. Over independent increases of up to 1%, the guaranteed saving falls to 3.15%. A checked allocation attains the new upper bound at the largest budgets, so a larger saving cannot hold throughout this range. The assumed inputs require 39.056%. Try `--example --relax 1.0001` to see a range that stays below the first jump.

Use `--group TIME VALUE ODDS` for small, distinct complete inverse groups at one time, with real upper bounds and integer witnesses. Earlier groups in different terminal labels are disjoint, so the tested witnesses combine. Each budget can grow independently from the value in `--test` up to that value times `--relax`. Use factor 1 for a single point. The old maximum for a label is the least of the individual maxima. If its value is uncertain, the program uses a lower bound to count absolute losses and an upper bound to normalize them. This can understate the improvement. The JSON includes each checked witness and the interval for the original sum of squares.

For other methods use `--part LABEL OLD TRIAL LIMIT PASSING` for each disjoint part. Supply a fixed old upper bound, a trial upper bound, an upper bound valid across the justified range, and the mass assigned at the largest budgets by one common feasible allocation. Use `'?'` for a missing mass. Repeat the label for parts that must be added before squaring. The program checks the arithmetic of supplied totals. Their feasibility, the range of budgets and the disjointness of the parts need separate evidence.

The report keeps `needs_transfer` even when the arithmetic succeeds. The required comparison has to hold on the intended population at arbitrarily large deadlines. The `allocation_blocks_target` result concerns the stated bounds and this particular calculation. A result of `unresolved` means the lower and upper estimates leave room for either outcome.

## When does a finite loss give a uniform saving?

First check whether the example still works at the budgets you can prove. In Proposition 16.3, allowing real weights leaves the maximum at 4,556. Increasing the parity budget by about 0.01648% admits starting integer 57545 and raises the maximum to 6,164. The two-bit budget can independently increase by up to 1%. Lemma 16.4 explains how to compare a different group with the finite calculation. Check the capacity of each preimage, which starting integers can supply each visit and the sum of its normalized costs.

Then measure **how much of the squared weight** improves. For each terminal label, sum the old bounds on its disjoint parts to obtain $U_i$. Do the same for the new bounds $V_i$. Include the parts whose bounds stay unchanged. Set $S=\sum_i U_i^2$. A label with $V_i\le (1-a)U_i$ loses at least the fraction $a(2-a)$ of its square. If all such labels account for a fraction $p$ of $S$, the total saving is at least $p a(2-a)$. Theorem 16.5 proves a converse. A uniform relative saving requires a fixed positive loss on a fixed positive share, even if the affected labels change with the deadline. For individual parts, weight each old bound by its label total as in (16.3).

Run the following from this directory. The installed Collatz constraint checker also accepts `visits` and `transfer` with the same arguments.

```sh
python3 -B visits.py --compare --relax 1.01
python3 -B transfer.py --group A 6265 4556 --group B 752 752
python3 -B transfer.py --loss 1709/6265 --baseline .0005 --discard 0
python3 -B transfer.py --loss 101/6265 --baseline .0005 --discard 0
python3 -B transfer.py --powers .000147 0
```

The two groups in the second command are a numerical illustration. Each `--group LABEL OLD NEW` adds a disjoint part. Repeat a label for several parts. The program reports the exact fractional reduction in the sum of squares and the strongest lower bound from one threshold. Use `--loss` to fix a particular threshold. Add `--json` for exact fractions and, in the visit test, the allocation and branches. With `--relax`, `relative_loss_lower` refers to the original budgets and `box_loss_lower` covers the full range of budget increases. An undecided search leaves the location of the first change open.

In Corollary 16.6 the baseline $B$ bounds $\delta^2 S/C$, and the discarded norm $E$ bounds $\|e\|_2/\sqrt C$. The default target for $R^*_\rho/C$ is $0.00030472$. **With the hypothetical inputs** $B=0.0005$ and $E=0$, a loss of $1709/6265$ requires at least 82.89% of the squared weight (exactly $3832391969/4623272250$ as a fraction). A loss of $101/6265$ would be insufficient even at full coverage. To check a proposed share supply `--coverage` as a fraction. The flag `needs_transfer` leaves the actual budgets, common population and unbounded sequence of deadlines to be proved.

Finally, look for one allocation that passes all the new tests. If its shortfall from the old bounds has norm at most $h\sqrt S$, Proposition 16.7 limits label coverage to $(h/a)^2$. Use `--repair h`, including any slack before deletions. For an estimate relative to $\sqrt C$ instead, the last command applies (16.9) to [W4286 §2](https://research-crafter.com/p/collatz/docs/W4286). Under those hypotheses, the old square on labels losing any fixed positive fraction is at most $C M^{-0.000294}$ up to logarithms. This concerns a fixed screened population and one maximizing allocation as $M$ grows. It does not bound the initial capacities or treat bounded $M$.

## What else can this framework decide?

**A second sufficient condition uses ordinary counts.** In §11 count groups through $Y$ alone. In marked group $i$ let $n_i$ count all members and $g_i$ the members congruent to $2$ modulo three. Count $g_i^2$ ordered pairs whenever $625g_i>216n_i$. Let $H$ be their sum. Corollary 11.2 proves that $H\le 0.01679C$ at arbitrarily large deadlines implies convergence. Conjecture 11.3 asks whether this happens. The number 0.01679 applies to a different count from the 0.0009 in Problem 10.4. Converting to that problem via (11.3) requires a stronger estimate, for example $H\le 0.00056C$.

**The equality case in an average can be tested.** For selected ordered pairs, Theorem 12.1 identifies exactly when the average of the early and late bounds equals the weight. A later group that cannot hold the sum of its early bounds forces a loss. Equation (12.3) combines such losses without charging the same pair twice. Proposition 12.2 computes the best upper bound available from those inequalities. In §12.2 two actual starting integers give an average of 197,607 squared units and a sharp joint bound of 74,498. They are diagonal pairs chosen to test the averaging step.

**An individual group can invalidate every choice of partners.** In §13.4 the full inverse group has 638 starting integers. Testing earlier groups separately permits threshold 680. A single group of capacity 427 at time 35 rules out threshold 428 for the whole example. One allocation attains 427 with 43 positive starting integers and 99 ordered mates. This finite comparison uses two illustrative coefficients and an endpoint that reaches 1.

### Questions for the next proof

1. For the selected pairs in [W4165 §1](https://research-crafter.com/p/collatz/docs/W4165), compute the difference in (12.2) or exhibit coefficients in (12.5). The required upper bound is on those same pairs, with the stated normalization. Neither the selection nor the saving is proved here.
2. For the large-mean escape argument in [W4248 §§5–6](https://research-crafter.com/p/collatz/docs/W4248), replace each local maximum by (13.3). Use (13.5) on starting integers required by the same comparison. A saving must persist across the disjoint groups in the same labels. The number 427 applies only to the finite example.
3. For the full population, bound the sum of the squared remaining capacities and the discarded norm in (11.5). Theorem 11.4 gives at most one possible survivor per group before the second odd step. At deadline 70 this early test alone still overestimates the final weight. Controlling later mergers and covering bounded mean group sizes remain necessary for this approach.

## Where the four constraints meet

For a first meeting at time $h$ between $a<b$, the two histories share all changes in weight from time $h$ onwards. Theorem 4.2 counts those changes twice in the pair weight. It uses the smaller starting integer's correction and the joining group's residue excess at the same meeting.

| Constraint | Quantity to control | Result |
|---|---|---|
| Synchronization and dispersion | Number and distribution of first meeting times for each smaller starting integer | Theorem 4.2 and equation (5.3) |
| Height and accumulated correction | Sum of reciprocal heights at odd steps before meeting | Equations (3.3)–(3.7) and Corollary 4.3 |
| Residue bias and merger frequency | Signed excess of each joining group relative to the previous quota | Lemma 4.1 bounds mergers of both signs above a specified relative size |
| Concentration and persistence | Fraction of smaller starting integers carrying the weight and how much they lose over time | Corollary 4.4 retains the diagonal and allows several families of pairs |

Equation (4.9) gives a necessary inequality for the entire population. When arrivals are small and $M\ge10^4$, the sum of the contributions from the increasing-pair families must exceed $0.0004M$. The example after Corollary 4.4 gives four simultaneous bounds that violate this requirement. Proving such bounds on the actual population is a separate problem.

Theorem 4.5 uses a cumulative distance restriction. One initial gap can supply a partner only once, even if it fits the distance limit at several times. The formula is optimal for the stated inequalities on real variables. Section 4.5 gives a case where the ordering of actual integers improves the bound further.

## Guide to the other results

| Research question | Read | Main limitation |
|---|---|---|
| How does next-step overlap affect the lower bound? | §§2 and 6.1–6.3 | Keep the cutoff fixed when changing the deadline. |
| What if the mean stays small? | §§6.4–6.6 | Equal starting integers can carry all the weight. The last meeting time contributes a boundary term. |
| How do signed losses enter the count? | §6.7 | The signed changes and the products of final weights give two ways to compute the same quantity. |
| How many partners can enter one larger starting integer? | §7 | Periodic endpoints require the repetition factor $L_b$. |
| How many nearby starting integers can contribute? | §8 | Charge early descents and the arrival count $E_n$ before applying the parity estimate. |
| Can a later merger replace many earlier products? | §9 | Four starting integers give a counterexample with ratio $539/160$. |
| How can different bounds be combined? | §10 | Theorem 10.2 identifies which pairs still need a cover. Overlapping tests need the correct quantifiers. |
| When is the large favorable fraction rare enough? | §11 | A single successful deadline is insufficient. |
| When is the average exact? | §12 | An optimum over pair weights need not come from weights on individual starting integers. |
| Can the same starting integers support all comparisons? | §13 | Only required leaves can be included in the lower bound on path costs. |
| What can one residue class provide at a visit? | §14 | The exact path minimum allows a different allocation for each path. |
| Can the same allocation support all the visits? | §15 | For general integer data the test for real masses is necessary. Additional restrictions may apply. |
| When do two bit lengths interact? | §16 | The finite budgets are examples. Prove the budgets separately on the intended support. |
| Can a finite loss persist? | Theorem 16.5 and Corollary 16.6 | Prove coverage in squared weight and include the discarded norm. |
| Can a nearly unchanged allocation pass? | Proposition 16.7 | The deficit must include any gap between the old bounds and that allocation. |
| Can the same deletion suppress many high fractions? | §17.2 | Changing the deleted set between steps changes the problem. |
| Can frequency improve a signed sum? | §§17.3–17.4 | Report the endpoint counts and prices. For an improvement identify which actual integers are available. |
| How do trits enter the signed comparison? | §§18.1–18.2 | The inner contribution depends only on endpoints. Changes in cutoff still matter. |
| How much can several signed bounds force? | §§18.3–18.4 | Compare (18.9) with a feasible fractional vector using the same states. |
| How much bias can survive a height cutoff? | Theorem 19.2 | Count one gap class at a time, with all members through the cutoff. |
| Can one charge a whole class to one member? | Theorem 20.1 and Proposition 20.2 | The smallest member is a multiple of a prescribed power of four. A partial class can still have a singleton. |
| Can the same starting integers pass every later prefix test? | Theorem 20.3 and Corollary 20.4 | Keep the original denominators and pay for the later even runs. |
| How are the examples obtained? | §21 | Finite computations cannot settle the late-deadline upper bounds. |

### Incoming weights at a fixed larger starting integer

Suppose $M$ grows, $X\ll M^\xi$ and the endpoints in §7 are nonperiodic. Fix $s=0.95$. For every fixed $\varepsilon>0$, the pairs with incoming weight $u_{bh}\le M^{p-\varepsilon}$ at their time $h$ and larger starting integer $b$ have total weight $o(C)$ for the exponents in the table. The last column also requires $E_n=o(C)$ and is rounded down.

| Assumed $\xi$ | Direct $p$ in §7 | After removing early descents in §8 |
|---|---:|---:|
| 1.150 | 0.85750 | 0.90754 |
| 1.185 | 0.82425 | 0.87429 |
| 1.228 | 0.78340 | 0.83344 |

For periodic endpoints test $L_bu_{bh}$ instead. The estimates leave larger weights uncontrolled. The explicit bound on $K_s$ is about $1.94\times10^{25}$ at $s=0.95$. A single counterexample would keep $M$ bounded, so the asymptotic argument needs a separate finite estimate.

## Reproduce the examples

Use Python 3.9 or newer with its standard library. Run these commands in this directory.

```sh
python3 -B verify.py
python3 -B mergers.py
python3 -B visits.py --check
python3 -B -m unittest -q test_saving
python3 -B -m unittest -q test_transfer
python3 -B -m unittest -q test_trits
python3 -B -m unittest -q test_gaps
python3 -B visits.py --compare --test 1 22 --test 2 24
python3 -B visits.py --test 2 24
python3 -B visits.py --group 13 5318 6 --test 1 1 --test 2 1
python3 -B pairs.py --deadline 70 --trial 110
python3 -B pairs.py --deadline 26 --through 1268 --smaller 1265
python3 -B pairs.py --deadline 14 --trial 81 --screen 4 2
python3 -B pairs.py --deadline 72 --trial 199 --anchor 299
python3 -B pairs.py --deadline 32 --through 2017 --anchor 1814
```

| Example | Expected result |
|---|---|
| Comparing 1 and 2 bits | The individual maxima are 7,817 and 6,265. The joint maximum is 4,556. The output lists the suppliers lost in each alternative. |
| Small standalone group | Age 13, state 5318, odd count 6. Both budgets equal 1 and the maximum is 1,204. Later capacities outside the chosen group are absent. |
| Smaller starting integer 1265 | Separate upper bound $13724/9801$, cumulative upper bound $94/99$, actual weight $4418/9801$ |
| Deadline 14 | $X=81$, $C=69$. Of 143 ordered pairs in the larger interval, 99 touch a removed starting integer. |
| Deadline 70 | $X=110$, $C=11$, $H=R=0$ despite two favorable marks. The upper bound before the second odd step is positive. |
| Complete group at time 41 | 233 favorable starting integers, 200 candidates before the second odd step and 64 after the quota tests. The program prints all 43 positive weights at threshold 427. |
| Deadline 72 | $X=199$, $C=28$, $R=256/121$. Start 293 has lost all its weight by time five. |
| Larger starting integer 1814 | The first meetings with surviving smaller partners occur at times 16, 25 and 28. Only time 28 has an earlier upper bound above one half. |

**First meetings after a change of witnesses.** Section 4 uses the first equal label of the fixed starting pair. The check in [verify.py](verify.py) follows two pairs with unit counting weight and enumerates all positive inverse states for the indicated terminal and remaining odd counts. There is no cutoff on restored starts.

- [Starts 132 and 134](https://research-crafter.com/p/collatz/map?step=N8217) have terminal 11 and four odd steps by time 10. At time two the only current pair is $(33,101)$. After a common odd step, both $(49,149)$ and $(50,152)$ meet the terminal conditions on the required affine line. Only the second is the image of the preceding pair.
- [Starts 22272 and 23361](https://research-crafter.com/p/collatz/map?step=N8226) first meet at 11 at time 19 with five odd steps each. At time nine, changing $(131,1232)$ to $(133,1250)$ preserves the two odd counts and the line $y=9x+53$. Following the new witnesses gives a first meeting at 44 at time 17. Both histories finish at the same label. Using 17 for the original pair would give an incorrect stopping time in Section 4.

Run `python3 -B verify.py` to check both examples. They illustrate a distinction in the populations. No uniform saving or change to the paper's weight bounds is inferred.

`visits.py` takes `--group TIME VALUE ODDS` and repeated `--test BITS BUDGET` options. It enumerates all positive inverse starting integers, so use small groups. It always uses the integer capacity (11.4), the full time range and one common allocation. The search computes individual minima and examines pairs of incompatible starting integers. It tries several greedy orders and checks each proposed witness directly. When the two bounds differ, the output is an interval. `--compare` reports how exclusions affect the supply of the other value of the next bit. The program does not solve the full optimization in Theorem 15.1 or impose all the comparison rules of §13.

`--trial` supplies a starting point for the exhaustive search. A trial must include at least one mark. The search refuses to certify a cutoff if the required scan exceeds `--limit` (default 500,000). `--through` fixes $Y=Z$ with no maximizing claim.

`--smaller` shows the relative excess, partner weight and optimizing allocation at each merger. `--anchor` fixes the larger starting integer and lists the smaller partners. `--screen N Q` counts the pairs affected by the first crossing of $Q$ by time $N$ and the separate arrival count. The two sets may overlap.

The JSON field `residues` reports $H$, $R^*$ and the earlier upper bound in §11, all at $216/625$. JSON rationals are strings. The program keeps all partitions and paths in memory for the selected window. Use small windows.

`make check` runs the finite tests, including 1,620 small optimization problems, 27 systems with overlapping tests and two enumerations of the comparison example. The visit tests check 512 prices and 25 pairs of budgets by exhaustive enumeration on a small tree with reduced capacities. `make pdf` builds [main.tex](main.tex) with pdfLaTeX, runs an extra pass if requested and checks the log. `make` runs both. The paper uses the standard article class, AMS mathematics packages, geometry, booktabs, microtype and hyperref. The repository's Lean check covers the Lean library. It does not verify these proofs.

## Research history and open work

The following project documents give the origins of the arguments and the problems that motivated them. The paper can be read without access to the project map.

| Topic | Project record | A useful contribution |
|---|---|---|
| Quota construction and common weight loss | [W3855](https://research-crafter.com/p/collatz/docs/W3855), [W3968](https://research-crafter.com/p/collatz/docs/W3968), [W4137](https://research-crafter.com/p/collatz/docs/W4137) | Bound the frequency of substantial relative deficits on the same weighted histories used in (4.9). |
| Actual partners and signed cancellation | [W4088](https://research-crafter.com/p/collatz/docs/W4088), [W3943](https://research-crafter.com/p/collatz/docs/W3943) | Control the restricted signed sum. The unrestricted estimate loses an exponential factor. |
| Early crossings and repeated visits | [W3829](https://research-crafter.com/p/collatz/docs/W3829), [W4175](https://research-crafter.com/p/collatz/docs/W4175), [W4217](https://research-crafter.com/p/collatz/docs/W4217), [W4219](https://research-crafter.com/p/collatz/docs/W4219) | Improve the explicit constant or bound repeated visits at periodic endpoints. |
| Sparse populations | [W4176](https://research-crafter.com/p/collatz/docs/W4176) | Compare estimates that keep odd counts with those based on endpoints alone. |
| Earlier products and later mergers | [W4162](https://research-crafter.com/p/collatz/docs/W4162), [W4170](https://research-crafter.com/p/collatz/docs/W4170) | Bound the cost of the remaining cover in (10.2) or give a counterexample to a proposed charge. |
| Comparison of early and late bounds | [W4007](https://research-crafter.com/p/collatz/docs/W4007), [W4165](https://research-crafter.com/p/collatz/docs/W4165) | Find a saving for the selected cells in their actual later groups. |
| Integer allocations on complete groups | [W4239](https://research-crafter.com/p/collatz/docs/W4239), [W4241](https://research-crafter.com/p/collatz/docs/W4241), [W4248](https://research-crafter.com/p/collatz/docs/W4248) | Extend the calculation of §13.4 to the actual spacing and signed comparisons. The coefficients 7 and 13 and the original local test come from W4248 §6. |
| Separate or shared supplies | [W4256](https://research-crafter.com/p/collatz/docs/W4256), [W4257](https://research-crafter.com/p/collatz/docs/W4257) | Freely chosen disjoint residues can still supply enough weight. Specify which residues each request can use and which portions can be reused. |
| Residues fixed by the starting integer | [W4263](https://research-crafter.com/p/collatz/docs/W4263), [W4264](https://research-crafter.com/p/collatz/docs/W4264), [W4265](https://research-crafter.com/p/collatz/docs/W4265) | Apply (14.3) and (14.5) on the original branches and the specified intervals. Distinct final choices do not imply disjoint earlier groups. The team results have additional hypotheses, including large mean and pure escape. |
| Removal at small cost | [W4282](https://research-crafter.com/p/collatz/docs/W4282), [W4286](https://research-crafter.com/p/collatz/docs/W4286) | Test an optimizer before pursuing a uniform saving. Keep both the norm lost to deletion and the slack in the original bound. |
| Changing the weights or cutoff | [W4192](https://research-crafter.com/p/collatz/docs/W4192) | Compare both measures on common labels, including omitted pairs and arrivals. |
| High fractions after exclusions | [W4392](https://research-crafter.com/p/collatz/docs/W4392), [W4393](https://research-crafter.com/p/collatz/docs/W4393), [W4394](https://research-crafter.com/p/collatz/docs/W4394) | Keep the stated alignment, range of lengths, peak and exceptional weight. Section 17 assumes a frequency bound when it uses one. It does not prove the project drafts' frequency estimates. |
| Signed comparison and changing cutoffs | [W4374](https://research-crafter.com/p/collatz/docs/W4374), [W4361](https://research-crafter.com/p/collatz/docs/W4361) | Section 18 retains the depth of each leaf in W4374 at the cubic maximum. Test the actual overlap and the changing terms of (18.6). A single inverse group cannot certify the required average. |
| Moving odd steps within a label | [W4440](https://research-crafter.com/p/collatz/docs/W4440), [W4441](https://research-crafter.com/p/collatz/docs/W4441), [W4443](https://research-crafter.com/p/collatz/docs/W4443) | Section 19 uses the complete-class phase calculation of W4441. The order lemma gives the exact cut through a class. Record the smallest member and compare the charge with (20.4) before estimating a boundary loss. |
| Forward shares on the same starting integers | [W4413](https://research-crafter.com/p/collatz/docs/W4413), [W4447](https://research-crafter.com/p/collatz/docs/W4447), [W4448](https://research-crafter.com/p/collatz/docs/W4448) | Section 20 works at one maximizing cutoff. The project documents also study integrated weights and stronger fractions under other hypotheses. Give an explicit change of measure before combining the results. |
| Concentration and arrivals | [N6889](https://research-crafter.com/p/collatz/map?step=N6889), [N7051](https://research-crafter.com/p/collatz/map?step=N7051), [N7356](https://research-crafter.com/p/collatz/map?step=N7356), [N7525](https://research-crafter.com/p/collatz/map?step=N7525) | Theorem 20.6 uses earlier counts directly, allowing bounded populations and arrivals in (20.8). Its support is measured in the squared weights of the original labels. A result on a separated tuple, a shifted pair population or an allocation after deletion needs its own comparison. |

The joint estimates in Section 23 use [the exact two-height lists](https://research-crafter.com/p/collatz/map?step=N7570) and the original merger quotas. Theorem 23.3 adapts the path argument of Solver 11 in [N7581](https://research-crafter.com/p/collatz/map?step=N7581), [N7578](https://research-crafter.com/p/collatz/map?step=N7578) and [N7587](https://research-crafter.com/p/collatz/map?step=N7587) to a fixed common time. It allows labels to merge and records both arrivals and the exceptional correction explicitly. The first-entry estimates on separate components are not assumed. For the broader twelve-word statistics see [N7562](https://research-crafter.com/p/collatz/map?step=N7562) through [N7564](https://research-crafter.com/p/collatz/map?step=N7564). Their population includes the second term of (21.6).

## Keeping the original test at smaller cutoffs

The [full paper](main.pdf), §24, gives a repeated comparison for the four-word singleton test in [Theorem 1.1 of the preprint](https://github.com/duyvt6663/collatz/blob/9e8f8de59f03ff64afde7e6b6fe9a8908875eecb/paper/synchronized-pairs/preprint.pdf). It uses the least maximum of $C(U)/U^3$, $t\ge10$, $X\ge2^{20}$ and survival of the marks through $X$ to time $2t$. Count every ordered pair, including equal starting integers. Test each favorable gap singleton in its original image list through $Y=\lfloor(3X+1)/2\rfloor$, from its second odd step onward, even when the cutoff on its parent is halved. This uses all four original parity words. The twelve-word estimates count a different population.

| Hypotheses in addition to the finite peak assumptions | Consequence for the fraction of pairs whose second starting integer passes |
|---|---|
| $M\le4$, $K\le0.8$ | At $17/50$ the passing fraction plus the weighted deficit in §24.2 exceeds $0.001838$. A positive deficit requires unfavorable rivals over 4% higher than a failing starting integer. |
| Every path in the relevant first failed cells has distinct inputs at least $2^{71}$, $M\le4$ | The fraction passing the strict $17/50$ test exceeds $0.000259$. With $K\le0.8$ it exceeds $0.002408$. |
| Same condition on paths, $M\le3$ | The fraction passing the weak $3/8$ test exceeds $0.000623$. |

Here $K$ is the squared size of the image lists through $X$, summed and divided by $C$. At the same peak the supporting labels have at least the passing fraction in squared weight, and the fraction with both starting integers passing is at least its square.

**Separate component result.** For a whole hypothetical nonconvergent component with minimum at least $2^{71}$, maximize using its own labels. On escape use eventual synchronization. On a cycle use first entry and include the short singletons specified in §24.4. The first comparison in §24.4 gives positive passing mass through $M=4.375$ at $17/50$ and through $M=3.335$ at $3/8$. Theorem 24.8 raises these thresholds to 5.22 and 4.08. Corollary 24.10 reaches **5.5 and 4.11** respectively. The height floor is a hypothesis. Transfer to a common late deadline after repeated laps, a uniform upper bound on $M$ and the opposing estimate needed for Problem 23.5 remain open. The arguments await independent review.

[N7591](https://research-crafter.com/p/collatz/map?step=N7591) builds on [W4520](https://research-crafter.com/p/collatz/docs/W4520) and [W4511](https://research-crafter.com/p/collatz/docs/W4511). At a smaller cutoff, consider a label containing just one starting integer, which is odd. Either no odd starting integer maps into that label, a favorable singleton passes, or at least three members occur by 1.03 times the cutoff. In the last case the label has gained at least eight ordered pairs. The exact replay checks 2,870 and 4,324 more integer cases. The list $44,45$ at length three, endpoint 17 and one odd step shows why the one starting integer must be odd. The favorable 44 violates the initial run limit.

[N7594](https://research-crafter.com/p/collatz/map?step=N7594) uses the finer ratio $1.028$ and labels of size three with exactly one even member. A multiple of four then gives a single even member at the next halving. The proof pays for that assignment at the next level. The replay checks another 8,990 cases. At $(e,r,l,g)=(18,10,17,0)$, lowering the coefficient $6.28$ to $6.27$ would fail by $2/25$.

Run the following in this directory with the standard Python library.

```sh
python3 -I -B dyadic.py
python3 -B -m unittest -q test_dyadic
python3 -B verify.py
```

The [exact replay](dyadic.py) checks 28,336 and 4,550 integer cases with minimum slack zero. The odd reciprocal upper bound rounds to 0.080850475074. The [tests](test_dyadic.py) compare short-word counts against direct enumeration and check first-entry labels on the ordinary cycle. At $t=20$ and fixed $X=630$, [verify.py](verify.py) checks the singleton $473=T(315)$. Its first cell contains $465,473,513$ with first synchronization times $15,0,19$ measured from the images. Dropping $513$ changes the favorable fraction from $1/3$ to $1/2$ and reverses both tests. The least peak is $63$ and the example fails survival.

[The repeated comparison](https://research-crafter.com/p/collatz/map?step=N7575), [height and component bounds](https://research-crafter.com/p/collatz/map?step=N7581) and [the integer example](https://research-crafter.com/p/collatz/map?step=N7585) record the evidence. The argument uses [first-entry lists](https://research-crafter.com/p/collatz/docs/W3981), [the chain estimate](https://research-crafter.com/p/collatz/docs/W4513) and the reciprocal-sum method in [N2605](https://research-crafter.com/p/collatz/map?step=N2605) and [N2622](https://research-crafter.com/p/collatz/map?step=N2622). N2622 gives a stronger numerical path bound. This replay uses a smaller grid sufficient for a ratio below $1.028$.

[The input control](dyadic.py) checks the odd inverse and the exchange of two even steps across one odd step. With Python 3.10 or newer, run it here with the repository's control harness. All 48 genuine stretches and the ordinary cycle pass. The shuffled, rearranged, synthetic, broken-link, rational, mirror and altered-rule samples have zero passes. These checks concern the local arithmetic alone.

```sh
python3 -I -B ../../tools/kill_test.py --test dyadic.py:integer_moves --samples 48
python3 -I -B ../../tools/kill_test.py --test dyadic.py:integer_moves --on cycle
```

## Early drops and delayed meetings

Section 25 in the [paper](main.pdf) estimates the one-parent mass at the same least cubic maximum. All pairs are ordered, including equal starting integers. Choose the original odd parents through $X$ of the singletons passing the strict $17/50$ or weak $3/8$ test. Keep the full image list through $Y=\lfloor(3X+1)/2\rfloor$ for every frequency. A label supplies a pass if at least one such parent belongs to it.

| Result | What it controls |
|---|---|
| [Proposition 25.1](https://research-crafter.com/p/collatz/map?step=N7609) | First crossings before $n$ steps cost $O(n^{4/3}/\sqrt Q)$ outside arrivals when $W=Qn^{1/3}\le X$. Proposition 8.1 gives a quadratic time factor. For $X=2^{71}, n=64, Q=2^{28}$ and zero arrivals through $X$, the two formulas for either orientation give less than $0.0441$ and more than $0.2539$ respectively. These compare upper estimates. |
| [Theorem 25.2](https://research-crafter.com/p/collatz/map?step=N7613) and [Corollary 25.3](https://research-crafter.com/p/collatz/map?step=N7614) | Count distinct supplying labels. With the floor $2^{71}$, both tests force passes avoiding the stated drops at every time through mean 1.95 at the stable common deadline, through 2 with $K\le0.8$, and through 2.4 on a component. At mean at most 2 on a component, more than $0.0022 C$ labels supply a pass meeting the bound with $L=4$. |
| [Lemma 25.4](https://research-crafter.com/p/collatz/map?step=N7615) and [Theorem 25.5](https://research-crafter.com/p/collatz/map?step=N7617) | A parity count in each interval controls the original squared measure. The upper bound on $m$ uses the number of different labels at the earlier time among the selected starting integers. If a fixed positive fraction of all pairs have met by $n$ after paying for arrivals, $M\ll n^{2.590578\ldots}/(1+\log n)^{4.090578\ldots}$. |
| [Theorem 25.7](https://research-crafter.com/p/collatz/map?step=N7620) | On one component, $M\ll X^{0.923839\ldots}/(1+\log X)^{2.994372\ldots}$ using escape or first entry. The proof uses the actual cubic maximum also above $X$. |
| [Proposition 25.8](https://research-crafter.com/p/collatz/map?step=N7622) | In the late common population with $M\le4$ and $K\le0.8$, zero strict passing mass requires $D(n_0)+D(n_1)>0.00046154 C$. Count both orientations of still-separated pairs in the original image lists at each time. The same pair can contribute twice. |
| [Theorem 25.9](https://research-crafter.com/p/collatz/map?step=N7625) | On the component, at mean at most 2 and $L=8$ the selected image groups have total squared quota above $0.000155 C$. At mean at most 2.05 and $L=16$ it exceeds $0.0000049 C$. Both results use the original selection, final quota threshold $17/50$ and the diagonal. |

The all-time estimate uses $w_b=2^k(k+1)(k+2)$ for $k=\lfloor\log_2 b\rfloor$ and $b=J_i(x)$. The required inequality is $T^i x>x/(L(w_b c_i)^{1/3})$. Use $c_i=1$ at the stable common deadline or on escape and $c_i=i+1$ for first-entry labels continued past entry. A late label may include several first-entry labels. The bound on their mean at the component peak does not transfer automatically. The result leaves [the late pair count](https://research-crafter.com/p/collatz/map?step=N7597) and an opposing estimate small enough for convergence open. The count comparison and the selected quota calculation use the component partition of [W4536 §4](https://research-crafter.com/p/collatz/docs/W4536) and the preprint reviewer’s suggestion in project note 22703. The statements await independent review.

The parity argument extends the individual-count calculation of [W3638](https://research-crafter.com/p/collatz/docs/W3638) and [W3629](https://research-crafter.com/p/collatz/docs/W3629) by grouping times before taking norms. Related estimates for full inverse groups appear in [W4007](https://research-crafter.com/p/collatz/docs/W4007) and [W4105](https://research-crafter.com/p/collatz/docs/W4105). The two-time calculation uses the original rectangles of [W4536](https://research-crafter.com/p/collatz/docs/W4536). The [collision examples](https://research-crafter.com/p/collatz/map?step=N7607) test multiplicity at one clock and reuse across clocks. In the first, four passing starting integers reach the same integer at time 77. In the second, four different labels through a common deadline of 56 share a landing at times 56, 53, 47 and 55. Both examples are at fixed cutoffs, with no assertion of maximality or permanence.

```sh
python3 -I -B crossings.py
python3 -B -m unittest -q test_crossings
```

The [exact replay](crossings.py) checks the crossing constants, exponents and five lower bounds for the number of supplying labels divided by $C$, and two quota bounds. The [tests](test_crossings.py) reconstruct both full integer lists and the fixed example at $473$, check actual peaks at times 14 and 20, compare the retained words with complete residue systems and recompute the component quota groups on the ordinary cycle. For the local arithmetic control use the repository harness with `--test crossings.py:affine_control` on both `--samples 48` and `--on cycle`. This control checks the integer affine relation only.

## Upper bounds from observed contacts

[Section 26](main.pdf#page=103) keeps the population and selected square $R_P$ of [Theorem 25.9](https://research-crafter.com/p/collatz/map?step=N7625). A contact is a common integer at possibly different times. Observe $H$ steps from all positive starting integers through $Z$. A connected piece must be kept or omitted as a whole, with the piece of $X$ required. Each piece uses one path of proposed cycle vertices for every starting integer, count and cutoff. Include the diagonal and keep the original two frequency tests separate. The quota rate is $17/50$ in both.

| Result | What the calculation retains |
|---|---|
| [Lemma 26.1](https://research-crafter.com/p/collatz/map?step=N7642) and [Theorem 26.2](https://research-crafter.com/p/collatz/map?step=N7645) | Bound $U_H$ uses the exact number of ordered pairs across pieces. [Bound $V_H$](https://research-crafter.com/p/collatz/map?step=N7656) charges missing squares using just the piece of $X$. Both allow missing favorable images in the original parity cells. |
| [Theorem 26.3](https://research-crafter.com/p/collatz/map?step=N7663) | Require a single partition of source labels. The trees used in $B_H$ must preserve all observed mergers, even those forced after $H$. At each fixed actual instance $R_P\le B_H\le\min(U_H,V_H)$ with all three upper bounds nonincreasing to equality. There is no uniform time in the proof. |
| [Theorem 26.4 and Corollary 26.5](https://research-crafter.com/p/collatz/map?step=N7652) | Charge a whole label if any aligned starting integer has a sufficiently large time advantage at any signed difference in odd counts. The product bound assumes the component minimum is at least $2^{71}$. On first entry both paths must have the same first cycle vertex. |
| [Proposition 26.6](https://research-crafter.com/p/collatz/map?step=N7664) | $F_H(D,A)$ bounds the number of unexposed original source labels with $g-17U/33\ge16/33$. It uses the same partition, excluding a class if any fragment has a witness. At $X=500$, $C=2684$, $H=300$, strict test, $L=8$, the threshold $(D,A)=(4,16)$ removes the label of 327 from 33 supplying labels on the ordinary cycle. |
| [Theorem 26.7](https://research-crafter.com/p/collatz/map?step=N7650) and [the two 72-bit checks](https://research-crafter.com/p/collatz/map?step=N7659) | A complete list of arrivals at a specified vertex through age $1.046q+O(1)$ can retain a singleton cubic maximum for arbitrarily large bit lengths $q$. The observed piece is isolated through $\lfloor0.523q\rfloor$. The separate integer $2^{72}-1$ has no other contact through step 72, then meets the path of $2^{71}-1$ in the observed graph at horizon 73. The two explicit 72-bit starting integers reach one at steps 477 and 600. |

**The remaining comparison.** Under the component hypotheses the first two rows below are proved in the paper as strict lower bounds on $F_H/C$ for every $H$. The last two use the additional price estimates proposed in [W4547 §10](https://research-crafter.com/p/collatz/docs/W4547) and [W4552 §7](https://research-crafter.com/p/collatz/docs/W4552#block-34408db17144). Subtract $(877/127)E$ from their normalized prices $0.0401798$ and $0.0023598$ and divide by 16. The remaining suppliers have $g\ge1$ and $U\le1$. The script checks this last arithmetic conditionally on those inputs. The extra parity thresholds in that comparison are separate from $D$.

| $M$ at most | $L$ | $D$ | $A$ | Lower bound on $F_H/C$ |
|---|---|---|---|---|
| 2 | 8 | 4 | 16 | 0.000039 |
| 2.05 | 16 | 6 | 64 | 0.00001129 |
| 2 | 8 | 3 | 7 | 0.0001409 |
| 2.05 | 16 | 4 | 24 | 0.00000216 |

[Proposition 26.8 and Lemma 26.9](https://research-crafter.com/p/collatz/map?step=N7667) add an exclusion on the image label. The fixed parity word of $r$ halvings identifies the original label even across cycle entry. In the code use `unexposed_upper` with `image_power=r` to exclude any multiple of $2^r$ through $Z$ in the pooled class. The direct proof with $(D,A,r)=(4,24,5)$ or $(6,96,6)$ leaves more than $0.0002114C$ or $0.00000175C$ labels respectively, even excluding those multiples at all heights. With the additional charge inputs above, the two choices $(3,24,3)$ and $(4,48,5)$ give $0.00012145C$ and $0.00000661C$ as strict lower bounds after the exclusion through $Z$. These comparisons concern the component labels. [W4570](https://research-crafter.com/p/collatz/docs/W4570) motivated the test with a restriction on initial halvings at a common deadline. The two-even move uses [W4547 §2](https://research-crafter.com/p/collatz/docs/W4547).

[Question N7665](https://research-crafter.com/p/collatz/map?step=N7665) asks for the opposite inequality at some horizon for every actual instance of one row. Its horizon may depend on the instance. [The original square comparison](https://research-crafter.com/p/collatz/map?step=N7631) remains open.

```sh
python3 -I -B contacts.py
python3 -I -B outlets.py
python3 -B -m unittest -q test_contacts
python3 -B saving.py --part y2 1 1 1 1 --part y5 1 1 1 1 --part y8 1 1 1 1 \
  --part y11 1 1 1 1 --part y14 1 16/33 16/33 16/33 --part y17 1 1 1 1
```

At $X=14,C=16,H=1$ the three bounds in order are $12,15,6$. From time six the image 14, after meeting 15 at $(20,4)$, has weight $16/33$. The last command uses those six selected groups, with the proportional rule fixed and no adjustable budgets. One sixth of the earlier square changes, and the resulting relative loss $833/6534$ is attained by the displayed weights. No coverage at a component peak is inferred. At $X=157,H=2,L=16$ the joins of $228,229,230,236$ at times 3, 5 and 14 leave zero selected weight despite a positive final quota. Both checks concern ordinary first entry at fixed cutoffs.

[contacts.py](contacts.py) includes the small exhaustive searches. They may take exponential time. The local inverse search raises an error if its node limit is exceeded. [test_contacts.py](test_contacts.py) checks the projection, cell counts, trees, first entries and visible comparisons independently. [outlets.py](outlets.py) includes the outward integer calculations, the inverse search through age 75 and the second search through the full bit length. The inverse bases and short-string estimate adapt [W3905 §§2–3](https://research-crafter.com/p/collatz/docs/W3905), which treats a shorter opening with a different closure in time. The smaller contact uses [N307](https://research-crafter.com/p/collatz/map?step=N307). The single-path calculation benefits from [the five-step review](https://research-crafter.com/p/collatz/map?step=N7642). These arguments await independent review.

## Testing growth on a pair

[Section 27](main.pdf#page=115) compares two trajectories up to the first time either accumulated correction reaches the initial gap. The lag counts odd steps. Figure 15 explains why this can differ from the number of iterations. Record each occurrence of a value separately, including any return to a value seen before.

For the numerical example in Corollary 27.2, run

```sh
python3 -I -B check_windows.py
python3 -B -c 'from check_windows import required_intervals; print(required_intervals(10**10, 10**18, 1, 30, 1))'
```

The output `(17, 235)` means that the selected lag is 17 and at least 235 disjoint intervals of joint growth are necessary under the assumptions of that example. The calculation does not produce a pair satisfying those assumptions. See [the checks](check_windows.py) and [the figure examples](test_illustrations.py).

## Counting contacts at different ages on the same path

### Twenty-seven arrival ages after a common multiplier record

[The contact estimate](https://research-crafter.com/p/collatz/map?step=N7884) in [W4764 (1)–(3)](https://research-crafter.com/p/collatz/docs/W4764) concerns **one** fixed reference trajectory. Count each $z\in[Z/8,Z]$ once if $T^i z=T^j y$ for that reference $y$ and $0\le i,j\le h$, with departures before contact at least $A/2$ on both histories. For $Z=X^\lambda$, $A=X^\alpha$, $h=\lfloor X^\rho\rfloor$ and $0<\rho<\alpha<\lambda$, the conditional upper is $(Z/A) h^{1+s} X^{o(1)}$ using $s=.92362879$ from [W4745](https://research-crafter.com/p/collatz/docs/W4745). This replaces the power $h^2$ in the second term of [N2752 (1)](https://research-crafter.com/p/collatz/map?step=N2752). The total avoiding every smaller trajectory in [N7869](https://research-crafter.com/p/collatz/map?step=N7869) remains open.

For the [unequal-age example](https://research-crafter.com/p/collatz/map?step=N7881) take $X=A=2^{160}$, $Z=2^{168}$ and $h=34$. Set $s_j=T^j(2923003274661805836407369665445032355661971610619)$. For each $0\le j\le26$ use the least odd $z$ in the shell reaching $s_j$ at age 8 with two odd departures and a strict record $2^8/3^2$ for the inverse multiplier. With departure dates $i<k$ the exact equation is $9z=256s_j-3\cdot2^i-2^k$. None of these 27 starts meets any $1\le y\le A$ with both dates through 34. They first visit $s_{26}$ at all ages 8 through 34. Shared age and rank at the record permit substantial reuse of a later state.

### Six distinct outputs reduce to two branches and then none

[W4758 §6](https://research-crafter.com/p/collatz/docs/W4758) uses $X=A=8$, $Y=80$, $d_y=3$ and one deletion. Observe $H$ steps from every odd $v\le Y$ prime to three, and $H+3$ steps from every $1\le y\le8$. The ordinary count keeps the least origin of each $T^H v$ outside the small starts' images at dates $H-3$ through $H+3$. At both $H=31$ and $62$ the representatives are $31,41,47,55,71,73$. Removing the heaviest $8/v$ gives $402681608/549320255$.

[The path restriction](https://research-crafter.com/p/collatz/map?step=N7888) in [W4767 §§1–3](https://research-crafter.com/p/collatz/docs/W4767) identifies equal integers at any observed dates. A nonperiodic trajectory can leave a connected piece only at its unique sink. Returning to that piece would make the sink periodic. A trajectory avoiding the component of 1 can therefore use at most one directed path per open piece. From $H=6$ through $50$ the six representatives form the only eligible set outside the component of 1. They lie in one piece with no small starts. The maximal lists in path order are $(41,31,47,71)$ and $(73,55,47,71)$. With the same deletion the maximum is $65400/136817$ throughout. At $H=51$, $T^{51}(71)=61$ and $T^{14}(61)=1$. The graph already contains both paths. Every eligible start now belongs to the component of 1.

Run `python3 -B verify.py` here. The lines beginning with `X=2^160` and `X=8` check the integer examples, including every horizon of the positive plateau. The conditional bound for permanent components in [W4767 (5)](https://research-crafter.com/p/collatz/docs/W4767) awaits review. These finite losses give no coverage of squared weight or estimate for [the cumulative loss at growing cutoffs](https://research-crafter.com/p/collatz/map?step=N7889).

### Later competitors on the same history

[W4771 §6](https://research-crafter.com/p/collatz/docs/W4771) gives $M_2=o(X^{.8493943179833281})$ at the cubic maximum under its translated estimate and predecessor input. This excludes the two $.85$ hypotheses in W4767 (5) for sufficiently large cutoffs. The $.835$ tests and the unmarked upper in N7869 remain separate.

[The signed comparison](https://research-crafter.com/p/collatz/map?step=N7895) of [W4773 (2)–(5)](https://research-crafter.com/p/collatz/docs/W4773) uses the **complete class** maximizing $D/H^{1.585}$ in [W4759](https://research-crafter.com/p/collatz/docs/W4759), where $D$ is the size minus one and $H$ the corrected height. Take $D\to\infty$, $H\le D^{1.15}$, entry rule 26 and the retained image weights at $.3413$ of [W4762](https://research-crafter.com/p/collatz/docs/W4762). With W4771, many odd sites $v$ require the signed difference to exceed $D^{.97572176}$ times the following price. For each $u\le v^3$ with a nonperiodic contact $T^j u=T^k v$ through $k\le\lfloor v^{.8748}\rfloor$, use $(v/u)/(1+|j-k|)$ once. Allow every $j$ and every rank. The proof awaits review. [The signed upper](https://research-crafter.com/p/collatz/map?step=N7897) is open.

For $v=7$ take all $u\le343$ in the ordinary component and allow the observation horizon to increase from zero to five. The number of origins rises from 50 to 305, the price from between 2.03911 and 2.03912 to between 5.93352 and 5.93353. Exactly nine origins arrive at equal ages by the last horizon. In particular 7 and 23 first meet at 20 at age five with four and three odd departures. The line beginning with `v=7` in the verifier reports the six counts. The example illustrates the role of later contacts and the unrestricted ranks. It gives no saving on the permanent population.

For the same conditional comparison, [W4846 (1)–(6)](https://research-crafter.com/p/collatz/docs/W4846) gives two additional weights for each first meeting. Put $Q=q_k(v)/q_j(u)$, where $q_i(x)=2^i/3^{J_i(x)}$. One can charge $(v/u)/(1+|4v+1-Q(4u+1)|)$. When $k>0$ one can also charge $v/u$ divided by the number of odd values in $[v/2,2v]$ among the first $k$ departures from $v$. Use the largest of the three weights once per start. This bounds arrivals at all depths by the next return to the interval. The argument in [N7981](https://research-crafter.com/p/collatz/map?step=N7981) awaits review.

Two exact tests in the component of 1 use the entire paths to first entry. Both meetings are at 20. For $u=168587$, $v=159359$ the ages are 56 and 216, with 27 and 128 odd departures. The corrected weight exceeds the first price by a factor greater than 154. For $u=871$, $v=469$ the ages are 107 and 11. Only the initial value on the latter path is odd and in the prescribed range before the meeting. The weight is exactly 97 times the first price.

For a separate check of [W4852](https://research-crafter.com/p/collatz/docs/W4852) and [W4855](https://research-crafter.com/p/collatz/docs/W4855), use all 77 positive inputs reaching 4 at age 20 with four odd departures, each counted once. Their paths have 569 distinct vertices through the deadline. For $q_i\ge1$ there are 65 distinct pairs of date and dyadic multiplier band. The verifier checks the common date and rank at every shared vertex and the identity $q_i(4T^iy+1)=4y+1+\sum_{h<i}q_h$. Run `python3 -B verify.py` and look for the lines beginning with `v=159359`, `v=469` and `z=4  age=20`. These examples and the rational exponent checks do not exclude the concentrated or long-excursion cases in [N7990](https://research-crafter.com/p/collatz/map?step=N7990).

### Can six passing bins share a passing interval?

The comparisons in [W4857](https://research-crafter.com/p/collatz/docs/W4857) and [W4861](https://research-crafter.com/p/collatz/docs/W4861) count every eligible predecessor in a list. [W4866](https://research-crafter.com/p/collatz/docs/W4866) examines translated sets inside such lists. Here is a finite test of the inference from the local signs to an enclosing interval. Use shift zero, $q=1$, rank $J_i$ equal to the number of odd departures, and the pairs $a,a+6$ for

$$
 a=8318225,\ 8355857,\ 8380433,\ 8465681,\ 8551697,\ 8625425.
$$

For each member $x$ and each age $0\le i\le46$, take the integers in $[a-1,a+6]$ with label $(T^ix,J_i(x))$. Give each unit weight. Write $P$ for their count and $f$ for the number congruent to two modulo three. All 564 tests have $f-.36P$ at least $.01$ per selected member in the list. The six pairs first agree in state and rank at ages $11,10,10,11,11,11$ in order. All twelve first agree at age 45 with label $(11,16)$.

For ages 45 through 53 the common state is outside the cycle. At each of these ages, invert both branches for that label over **all** positive integers. Among all intervals containing the twelve, the maximum of $1000f-352P$ is $-309240$ at every age. For example $[8318069,8626208]$ at age 45 gives $P=15120$ and $f=5013$. In the sorted list of predecessors this maximum equals the largest prefix score through or beyond the last member minus the smallest prefix score strictly before the first. Without the containment requirement, the longest passing intervals in number of entries have sizes $636,1218,1218,1218,1218,1218,1218,1780,1780$. Both thresholds $.35217296$ and $.35217299$ give this answer for $f/P$. See [W4868](https://research-crafter.com/p/collatz/docs/W4868) for the independent forward search. These examples establish no uniform loss for the growing maximum.

### Can two visits recover the same displacement?

[W4872](https://research-crafter.com/p/collatz/docs/W4872) and [W4876](https://research-crafter.com/p/collatz/docs/W4876) use matching low bits of two positive integers. Under the growth hypotheses the latter asks for control of two populations. In one, both starts arrive at the same nonperiodic state at equal duration and rank with signed tests on the original lists. In the other, one start reaches the other on a single simple path after a lag greater than $Y^{.448}$ in the band $[Y,2Y)$. [W4882](https://research-crafter.com/p/collatz/docs/W4882) adds equal ranks at prescribed dates.

On the path from 4395 take ages $(4,31)$ and $(14,22)$, giving $(7418,7154)$ and $(5285,5021)$. Both oriented pairs start with difference $-264$. Each agrees in its first three parity bits and disagrees at the fourth. At age six relative to each start, both differences equal $-112$, with three odd departures for all four. At age seven the differences equal $-168$. All 32 visited states through age seven are distinct. The trajectory from 5285 reaches 5021 at age eight. Equal differences can therefore return after the parity bits separate. The short lag leaves the required upper on long paths open. [W4883](https://research-crafter.com/p/collatz/docs/W4883) gives a separate test of the interval bound on disjoint short paths.

Run `python3 -B verify.py` for both checks. Look for the lines beginning with `bins=6` and `seed=4395`.

### How many disagreements can a signed comparison tolerate?

On the path from 3335 the visit to 3431 comes at age 38 with 24 odd departures. The lag exceeds $2048^{.448}$. In [W4888](https://research-crafter.com/p/collatz/docs/W4888) the two paths lose equality of their odd counts and regain it on both $[21,26]$ and $[26,34]$. The gaps change from 644 to 544 to 516 at these three relative dates. These are disjoint path segments through age 36, with inverse multiplier at most $128/81$. This checks the return calculation for one pair.

[W4894](https://research-crafter.com/p/collatz/docs/W4894) bounds the number of partners with few disagreements in the populations of W4876. At a given age, enough subsequent bits identify the positive integer at that age. When the states are distinct, specifying the differing bit positions relative to one path therefore identifies its partner. The estimate leaves pairs with many disagreements. Here are two tests at zero shift with unit weights and complete bins of 16 starts. Use $P,f$ as above at every age and include the common deadline.

- Take $N\ge30$, $Z=2^{11N}c$ with $3\mid c$ and $3^{7N}c\equiv465\bmod128$. In $[Z-64,Z-49]$ the paths from offsets $-61,-55$ first agree in state and rank at age $11N+7$. They disagree $8N+4$ times. Every tested row containing a chosen member has $f-.36P\ge.28$. The uncentered corrections stay below 61.
- In [W4896](https://research-crafter.com/p/collatz/docs/W4896) take $N\ge0$, $m=69+2N$, $r=40+N$, $Z=2^m c$ with $3\mid c$ and $3^r c\equiv3\bmod8$. In $[Z+32,Z+47]$ the offsets 41 and 47 are the only members of their rows up to their merger at $m+3$. They disagree $2N+38$ times. Their corrections grow as $(4/3)^N$. Including **all positive inputs** to the final label gives $1000f<352P$ for each $20\le N\le46$. The finite range matters.

### Do complete signed tests imply the size bound at a maximum?

For a separate example let $Z=9\cdot2^{324}$ and take offsets 19472831 and 38445503. The first meeting is at age 327 with rank 190 after 140 disagreements. Both paths pass the opening, interval and run tests of [W4759](https://research-crafter.com/p/collatz/docs/W4759). For each group from age 20 onward the score in its equation (1), after all deductions and before shares, is at least $.6587$. This pays $.01$ per chosen start. On the complete terminal list, $(P,F(k+1,E),F(k+1,E-1),D,B)=(1106,580,184,1,0)$. The resulting score is $17.2222$. The size bound at the proposed maximum would allow only $1+\lfloor1.902(580-1)\rfloor=1102$ images. These two paths reach 1. The example misses a necessary condition by four even though the signs pass.

Run `python3 -B verify.py` for the visit, the positive bins, both paths at age 327 and the size comparison. The two independent enumerations of all 1,106 inputs and the checks on all 670 age-20 cells are in [W4896 §4](https://research-crafter.com/p/collatz/docs/W4896). Neither example gives a uniform saving for a growing maximum.

### How far do the neighboring size tests go?

Use $F_z(t,k)$ for the complete count reaching $z$ after $t$ steps with $k$ odd departures, $P=F_z(t,k)$, $s=F_z(t+1,k+1)-1>0$, $c=1+1/(3\cdot2^{20})$. The necessary conditions in [W4759 (3)](https://research-crafter.com/p/collatz/docs/W4759) include

$$
 F_z(t+1-d,k+1-b)\le 1+\lfloor s(3^b c^d/2^d)^{317/200}\rfloor
$$

for $1\le d\le t+1$, $0\le b\le d$. Let $z_0$ be the least positive representative of $z$ modulo $3^{k+1}$. Adding $3^{k+1}u$ to $z_0$ adds $2^{t+1-d}3^b u$ to each input on the left. Subtracting the shift gives the converse since a nonpositive input cannot reach $z_0$. This includes the source at $d=b=0$.

The finite sweep in [W4899](https://research-crafter.com/p/collatz/docs/W4899) covers $2^t z_0/3^k\le2^{29}$. The tests through depth 11 force $P\le63$. Through depth 16 they force $P\le47$. This includes periodic terminals. In the latter check 19,650,968 direct labels remain after imposing the height, at least 48 entries and the necessary favorable fraction $.35$. Two remain at depth 15. Both fail at $(d,b)=(16,11)$ with 143 entries against a cap of 136. Competing lists outside the search cutoff give lower bounds only, sufficient to certify failures. Larger reduced heights remain open.

Run `python3 -B verify.py` for the exact cap arithmetic on the last seven labels of these two tests. The [full census and separate forward check](https://research-crafter.com/p/collatz/docs/W4899) include the input counts, search limits and replay commands.

### When a nonperiodic state has two arrival dates

[W4777 §5](https://research-crafter.com/p/collatz/docs/W4777) and [the physical vertex count](https://research-crafter.com/p/collatz/map?step=N7902) in [W4778 §2](https://research-crafter.com/p/collatz/docs/W4778) concern the extension of W4773 (2) to [W4774 (1)](https://research-crafter.com/p/collatz/docs/W4774). This maximum ranges over all finite rows of duration at least $\lceil\log_2 m\rceil+12$. For growing $D$ and $H\le D^{1.15}$ take the retained original image shares at $.3413$. If a fixed fraction pays at least $D^{1/.92162591}$ in additive correction by the earlier of first entry and the deadline, W4778 recovers the price lower by summing the signed count over occupied labels at each nonperiodic vertex from age 20. Without this pre-entry contribution the simultaneous rank comparisons in W4778 §3 apply. Both claims await review and the [return problem](https://research-crafter.com/p/collatz/map?step=N7904) remains open.

For a unit-count test in the component of 1 take the whole residue-two portion of the row at 2, age 36, odd count 15. It has 233 members. At ages at least 20 and strictly before each first entry, 70 of the 115 vertices have more than one date. The images 5783 and 7697 reach 37 at ages 20 and 22 with odd counts 8 and 9, respectively. Their five-count differences there are 1.4436 and 1.6654. The line beginning with `v=37` in the verifier checks both complete comparisons by forward enumeration. A common deadline on a cycle can therefore cost uniqueness of dates even at a vertex outside that cycle.

### Selecting the clock once at an endpoint

[The complete-row test](https://research-crafter.com/p/collatz/map?step=N7910) in [W4784 §§1–5](https://research-crafter.com/p/collatz/docs/W4784) uses the full counts and odd counts of a finite row. The maximum divides the larger of two size-dependent weights by the corrected height. This follows [the two changes of weight in N7905](https://research-crafter.com/p/collatz/map?step=N7905). For the marked components of [W4774](https://research-crafter.com/p/collatz/docs/W4774), the conditional argument gives a single source with both source and image lists of size at least three throughout the new protected interval. The original favorable images retain more than $.0002(K-1)$ share at $.340465$ with the age-18 charge of [W4779](https://research-crafter.com/p/collatz/docs/W4779). The endpoint can differ from the one in W4779. The proof awaits review. The integer verifier in W4784 §6 checks the two tables and their repeating tails.

For an ordinary unweighted comparison use the five endpoints in [W4780](https://research-crafter.com/p/collatz/docs/W4780) and [W4782](https://research-crafter.com/p/collatz/docs/W4782). At 1256 the singleton 703 arrives at age 80 and rank 51. Its double 1406 and 1407 form the entire row at age 81 with that rank. At age 86 and rank 53 the entire row is $4996,4997,4998,5003$. It has $64/9$ times the singleton's height and its first size weight is $2^{1987/700}>64/9$. It outscores both earlier rows. The line beginning with `z=1256` in the verifier checks this fourth member and the five images at age 85 and rank 52 by enumerating positive starts through the exact height. This is a comparison at one endpoint in the component of 1.

### Four ties through age 20

[The fixed comparison](https://research-crafter.com/p/collatz/map?step=N7921) in [W4791](https://research-crafter.com/p/collatz/docs/W4791) changes the maximum in W4784. On the same marked population it pays the [full age-20 price of W4759](https://research-crafter.com/p/collatz/docs/W4759) or uses a lighter price with the four possible exceptions of [W4781 §2](https://research-crafter.com/p/collatz/docs/W4781). In the latter case the initial row already has at least 20 inputs including 11 odd ones and its image row has at least 31 inputs. For $p=.340465$ the fixed shares exceed $.00015(K-1)$ and work through at least $\lfloor m/1400\rfloor$ further dates. The conditional proof and the two integer table checks are in W4791 for review.

The verifier checks the three individual favorable inputs $1468610,143495,288962$ and one translate of each. They reach $27568,8081,16274$ at age 20 with ranks $9,10,10$ respectively. For each interval $[a,b)$ in W4781 §2, fix the first $a$ parity bits and the state and rank at $b$. Among **all** positive alternatives exactly one input has each residue modulo three. At the same three endpoints the inputs $43563,3591,8571$ have respective ages $7,2,7$ and ranks $4,2,5$. All are three modulo twelve. This checks the supplier arithmetic and ties. It leaves open whether a maximizing row can require an exception.

## Contribute a result

For Section 27 include the population, its cubic bound, the two starting integers and the exact stopping rule. Identify the first path that reaches the required correction, then give the number of parity disagreements and the maximum number of occurrences of any one value. State which of the two inequalities in (27.3) the proposed estimate would violate. A conclusion about a pair needs a separate argument showing that this population contains such a pair.

For a figure, include its numerical data in [test_illustrations.py](test_illustrations.py) and check the caption against the computed values. Run `make check` and `make bundle` before requesting review.

For Theorems 23.1 and 23.3 report the parent and image labels separately. Give $t,X,Y,Z$, the selection, the original denominators, the diagonal and both orientations of distinct pairs. Specify the contribution from every source removed in the comparison. Check the earlier quotas before discarding any supplier. If a width assumption is used, report the cost of each omitted list as a **square** and give the stopping time. For a reproducible example, extend [test_framework.py](test_framework.py).

For the parity tests state whether equality passes, which words are eligible and whether maximality and survival were verified. Keep the four and twelve words distinct. Include an example in [test_preprint.py](test_preprint.py) or [test_gaps.py](test_gaps.py). Add new proofs to [main.tex](main.tex) with all assumptions stated. The short paper is a separate, stable reading copy. Rebuild with `make bundle`.

For a gap class give one member, age, rank, cutoff and the counts in all three residues. Include a [replay](#check-a-height-cutoff). For a proposed bound on the twelve words, report the full signed score, the score on the selected words, and the two counts before and after the later run test. Specify which maximum was used and which survival hypotheses were verified.

For inverse trits, include the [fixed deletion check](#what-can-frequent-high-trit-fractions-prove) and the signed prices. For a [signed comparison](#test-a-signed-comparison), give the actual shifts, states, cutoffs and normalization, plus the excess charged in (18.9). Include the best fractional obstruction you found or identify the missing inputs. Add replayable examples to [test_trits.py](test_trits.py).

For a proposed finite saving, include the [three checks](#review-a-proposed-saving) and the source of each input. A failed comparison is useful when it identifies which assumption would need to improve.

A corrected inequality, a failed inference or a small integer example can be useful. Follow the [project convention](https://research-crafter.com/p/collatz/docs/W1244#block-7c3b32da9acc). Include these details in a contribution.

1. Identify the affected result or equation.
2. Specify the starting integers, weights, cutoff, deadline and first meeting times.
3. State what improves or fails, by how much, and under which assumptions.
4. Supply a proof or replay command with the expected output and the strongest counterexample tested.
5. Link the map evidence and state which cases and reviews remain open.

For an example, add an assertion to [verify.py](verify.py), [mergers.py](mergers.py), [visits.py](visits.py) or [test_transfer.py](test_transfer.py). When proposing a uniform saving, include a budget range, the coverage from (16.3), and the best passing allocation tested. For a proof change, include all assumptions and arguments in [main.tex](main.tex), rebuild the PDF and update any affected references in this guide. Keep internal project links in this guide. Open a focused PR linking the map record. If the argument is incomplete, record the gap as a question on the map.
