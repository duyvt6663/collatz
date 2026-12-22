# Synchronized pairs in the Collatz map

[Paper](main.pdf) · [TeX source](main.tex) · [Example program](pairs.py) · [Verification](verify.py) · [Inverse group example](mergers.py)

Duy Khanh Le (corresponding author, [duyvt6663@gmail.com](mailto:duyvt6663@gmail.com)), Khanh Linh Nguyen and Tu Phan Manh Nguyen.

Working draft 0.4, 23 December 2026. The manuscript contains its own definitions, proofs and examples. The research history below is for contributors. The mathematical arguments await independent review.

## What has been proved in the draft?

Corollary 2.2 gives a sufficient condition for convergence. At a deadline $t$, count ordered pairs of starts that have the same endpoint and odd count and are still outside the trivial cycle. Include equal starts. Choose the least cutoff $X$ maximizing this count divided by $X^3$. Write $C$ for the count at $X$, $N$ for the number of marked starts there, and $M=C/N$.

Section 2 assigns weights to starts in a slightly larger interval. A group has positive quota only if more than 34% of its members belong to the specified residue class within the cutoff. A start that loses all its weight cannot regain it. Let $R$ be the total final weight of the synchronized ordered pairs.

If $R\le 0.0009C$ at arbitrarily large deadlines, every positive start reaches $1$. A counterexample would force $R>0.0009C$ at every sufficiently large deadline. **Problem 10.4 asks whether the upper bound holds often enough.** That remains open. The same argument covers nontrivial cycles and escape.

## What can this framework decide?

**A second sufficient condition uses ordinary counts.** In §11 count groups through $Y$ alone. In marked group $i$ let $n_i$ count all members and $g_i$ the members congruent to $2$ modulo three. Count $g_i^2$ ordered pairs whenever $625g_i>216n_i$. Let $H$ be their sum. Corollary 11.2 proves that $H\le 0.01679C$ at arbitrarily large deadlines implies convergence. Conjecture 11.3 asks whether this happens. The number 0.01679 applies to a different count from the 0.0009 in Problem 10.4. Converting to that problem via (11.3) requires a stronger estimate, for example $H\le 0.00056C$.

**The equality case in an average can be tested.** For selected ordered pairs, Theorem 12.1 identifies exactly when the average of the early and late bounds equals the weight. A later group that cannot hold the sum of its early bounds forces a loss. Equation (12.3) combines such losses without charging the same pair twice. Proposition 12.2 computes the best upper bound available from those inequalities. In §12.2 two actual starts give an average of 197,607 squared units and a sharp joint bound of 74,498. They are diagonal pairs chosen to test the averaging step.

**An individual group can invalidate every choice of partners.** In §13.4 the full inverse group has 638 starts. Testing earlier groups separately permits threshold 680. A single group of capacity 427 at time 35 rules out threshold 428 for the whole example. One allocation attains 427 with 43 positive starts and 99 ordered mates. This finite comparison uses two illustrative coefficients and an endpoint that reaches 1.

### Questions for the next proof

1. For the selected pairs in [W4165 §1](https://research-crafter.com/p/collatz/docs/W4165), compute the difference in (12.2) or exhibit coefficients in (12.5). The required upper bound is on those same pairs, with the stated normalization. Neither the selection nor the saving is proved here.
2. For the large-mean escape argument in [W4248 §§5–6](https://research-crafter.com/p/collatz/docs/W4248), replace each local maximum by (13.3). Use (13.5) on starts required by the same comparison. A saving must persist across the disjoint groups in the same labels. The number 427 applies only to the finite example.
3. For the full population, bound the sum of the squared remaining capacities and the discarded norm in (11.5). Theorem 11.4 gives at most one possible survivor per group before the second odd departure. At deadline 70 this early test alone still overestimates the final weight. Controlling later mergers and covering bounded mean group sizes remain necessary for this approach.

## Where the four constraints meet

For a first meeting at time $h$ between $a<b$, the two histories share all changes in weight from time $h$ onwards. Theorem 4.2 counts those changes twice in the pair weight. It uses the smaller start's correction and the joining group's residue excess at the same meeting.

| Constraint | Quantity to control | Result |
|---|---|---|
| Synchronization and dispersion | Number and distribution of first meeting times for each smaller start | Theorem 4.2 and equation (5.3) |
| Height and accumulated correction | Sum of reciprocal heights at odd departures before meeting | Equations (3.3)–(3.7) and Corollary 4.3 |
| Residue bias and merger frequency | Signed excess of each joining group relative to the previous quota | Lemma 4.1 bounds mergers of both signs above a specified relative size |
| Concentration and persistence | Fraction of smaller starts carrying the weight and how much they lose over time | Corollary 4.4 retains the diagonal and allows several families of pairs |

Equation (4.9) gives a necessary inequality for the entire population. When arrivals are small and $M\ge10^4$, the sum of the contributions from the increasing-pair families must exceed $0.0004M$. The example after Corollary 4.4 gives four simultaneous bounds that violate this requirement. Proving such bounds on the actual population is a separate problem.

Theorem 4.5 uses a cumulative distance restriction. One initial gap can supply a partner only once, even if it fits the distance limit at several times. The formula is optimal for the stated inequalities on real variables. Section 4.5 gives a case where the ordering of actual integers improves the bound further.

## Guide to the other results

| Research question | Read | Main limitation |
|---|---|---|
| How does next-step overlap affect the lower bound? | §§2 and 6.1–6.3 | Keep the cutoff fixed when changing the deadline. |
| What if the mean stays small? | §§6.4–6.6 | Equal starts can carry all the weight. The last meeting time contributes a boundary term. |
| How do signed losses enter the count? | §6.7 | The signed changes and the products of final weights give two ways to compute the same quantity. |
| How many partners can enter one larger start? | §7 | Periodic endpoints require the repetition factor $L_b$. |
| How many nearby starts can contribute? | §8 | Charge early descents and the arrival count $E_n$ before applying the parity estimate. |
| Can a later merger replace many earlier products? | §9 | Four starts give a counterexample with ratio $539/160$. |
| How can different bounds be combined? | §10 | Theorem 10.2 identifies which pairs still need a cover. Overlapping tests need the correct quantifiers. |
| When is the large favorable fraction rare enough? | §11 | A single successful deadline is insufficient. |
| When is the average exact? | §12 | An optimum over pair weights need not come from weights on individual starts. |
| Can the same starts support all comparisons? | §13 | Only required leaves can be included in the lower bound on path costs. |
| How are the examples obtained? | §14 | Finite computations cannot settle Problem 10.4. |

### Incoming weights at a fixed larger start

Suppose $M$ grows, $X\ll M^\xi$ and the endpoints in §7 are nonperiodic. Fix $s=0.95$. For every fixed $\varepsilon>0$, the pairs with incoming weight $u_{bh}\le M^{p-\varepsilon}$ at their time $h$ and larger start $b$ have total weight $o(C)$ for the exponents in the table. The last column also requires $E_n=o(C)$ and is rounded down.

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
python3 -B pairs.py --deadline 70 --trial 110
python3 -B pairs.py --deadline 26 --through 1268 --smaller 1265
python3 -B pairs.py --deadline 14 --trial 81 --screen 4 2
python3 -B pairs.py --deadline 72 --trial 199 --anchor 299
python3 -B pairs.py --deadline 32 --through 2017 --anchor 1814
```

| Example | Expected result |
|---|---|
| Smaller start 1265 | Separate upper bound $13724/9801$, cumulative upper bound $94/99$, actual weight $4418/9801$ |
| Deadline 14 | $X=81$, $C=69$. Of 143 ordered pairs in the larger interval, 99 touch a removed start. |
| Deadline 70 | $X=110$, $C=11$, $H=R=0$ despite two favorable marks. The upper bound before the second odd departure is positive. |
| Complete group at time 41 | 233 favorable starts, 200 candidates before the second odd departure and 64 after the quota tests. The program prints all 43 positive weights at threshold 427. |
| Deadline 72 | $X=199$, $C=28$, $R=256/121$. Start 293 has lost all its weight by time five. |
| Larger start 1814 | The first meetings with surviving smaller partners occur at times 16, 25 and 28. Only time 28 has an earlier upper bound above one half. |

`--trial` supplies a starting point for the exhaustive search. A trial must include at least one mark. The search refuses to certify a cutoff if the required scan exceeds `--limit` (default 500,000). `--through` fixes $Y=Z$ with no maximizing claim.

`--smaller` shows the relative excess, partner weight and optimizing allocation at each merger. `--anchor` fixes the larger start and lists the smaller partners. `--screen N Q` counts the pairs affected by the first crossing of $Q$ by time $N$ and the separate arrival count. The two sets may overlap.

The JSON field `residues` reports $H$, $R^*$ and the earlier upper bound in §11, all at $216/625$. JSON rationals are strings. The program keeps all partitions and paths in memory for the selected window. Use small windows.

`make check` runs the finite tests, including 1,620 small optimization problems, 27 systems with overlapping tests and two enumerations of the comparison example. `make pdf` builds [main.tex](main.tex) twice with pdfLaTeX and checks the log. `make` runs both. The paper uses the standard article class, AMS mathematics packages, geometry, booktabs, microtype and hyperref. The repository's Lean check covers the Lean library. It does not verify these proofs.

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
| Changing the weights or cutoff | [W4192](https://research-crafter.com/p/collatz/docs/W4192) | Compare both measures on common labels, including omitted pairs and arrivals. |

## Contribute a result

A corrected inequality, a failed inference or a small integer example can be useful. Follow the [project convention](https://research-crafter.com/p/collatz/docs/W1244#block-7c3b32da9acc). Include these details in a contribution.

1. Identify the affected result or equation.
2. Specify the starts, weights, cutoff, deadline and first meeting times.
3. State what improves or fails, by how much, and under which assumptions.
4. Supply a proof or replay command with the expected output and the strongest counterexample tested.
5. Link the map evidence and state which cases and reviews remain open.

For an example, add an assertion to [verify.py](verify.py) or [mergers.py](mergers.py). For a proof change, include all assumptions and arguments in [main.tex](main.tex), rebuild the PDF and update any affected references in this guide. Keep internal project links in this guide. Open a focused PR linking the map record. If the argument is incomplete, record the gap as a question on the map.
