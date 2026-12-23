# Mathematical review of Synchronized pairs in the Collatz map

Duy Khanh Le, Tu Phan Manh Nguyen, Khanh Linh Nguyen, Hai Nam Duong

Correspondence to Duy Khanh Le at [duyvt6663@gmail.com](mailto:duyvt6663@gmail.com).

Working draft after [review candidate 3](https://github.com/duyvt6663/collatz/tree/87df77b90284b4e57a487d38e30e60689dbd96ff/paper/synchronized-pairs), 23 December 2026 · [Full paper](main.pdf) · [TeX](main.tex) · [Computational guide](ancillary.md)

## Scope of the claim

Corollary 2.2 proves an implication. If the weighted pair count satisfies $R\le 0.0009C$ at arbitrarily late deadlines, the Collatz conjecture follows. A counterexample would force the reverse strict inequality at **every sufficiently late deadline**. The missing part is the proposed upper estimate. Section 28 describes the gap between finite examples and that estimate.

Check which population each proof uses. Marking a starting integer up to one deadline does not ensure that its next value is still marked at that deadline. First entry into a cycle, comparison at a common time and a population closed under iteration have different hypotheses. The last distinction matters in Section 27.

## Questions for a mathematical reader

| Location | What to check |
|---|---|
| Sections 2–4 | Check which starting integers are marked, which labels merge, the normalization by $C$ and the diagonal. In Theorem 4.2 check that a negative merger after first meeting reduces both members' weights. Corollary 2.2 uses a bounded cutoff for a putative permanent miss. |
| Sections 5–11 | Verify the admissible displacements and both orientations. Check the treatment of repeated values on cycles and the eligibility of each part in the cover. In Section 11 the original denominator is the entire group through $Y$. |
| Sections 12–16 | Check the distinction between reusable and disjoint demands. The common allocation must obey the original capacities at every containing group. Identify any finite comparison being used without a lower bound on the covered squared weight. |
| Sections 17–18 | The same rivals must be deleted throughout a path. Check the scope of conditional frequency assumptions and the signed comparison at a changing cutoff. |
| Sections 19–20 | Recheck the ordering of the starting integers, the reduction to three free indices, and the tests on all 131,124 short prefixes. The sharp bound assumes an initial segment. A proof allowing arbitrary deletions would require new input. |
| Sections 21–22 | Check the two thresholds at equality, the injection obtained by deleting a block of even steps, the use of original parity denominators, and survival in the norm estimates. In Proposition 22.1 allow signed integers after translation until positivity has been proved. The examples concern different starting integers as the deadline varies. |
| Theorem 23.1 | Distinguish labels of parents at time $t$ from labels of their images at $t-1$ and $t$. Sum the lower bounds inside each final label before squaring. Verify the weight lost to arrivals and the floor in the off-diagonal estimate. Check the time at which partner quotas apply. |
| Theorem 23.3 | Each vertex has at most one outgoing edge. Several paths can enter the same vertex. Check disjoint lists, the tail estimate using the original maximizing height, and both subtractions in (23.7). Corollary 23.4 gives a disjunction. The exceptional contribution is still uncontrolled. |
| Proposition 23.6 | Compare the full dyadic period with a truncated interval of marked left endpoints. The full-period result does not by itself control the maximizing interval. |
| Section 24 | Check the unchanged frequency denominator after halving, the deficit and the height floor. Review first-entry labels, including short singletons, separately from common late deadlines. |
| Proposition 25.1 and Theorem 25.2 | Check the two directions of projection separately. One source determines one destination at a fixed time and odd count. In the reverse direction, first-entry labels after entry can cost a factor equal to the time plus one. The collisions in §25.9 use complete lists. |
| Corollary 25.3 | Count distinct labels supplying a passing parent at each cutoff. Verify the indicator payment and the geometric discount for each smaller cutoff. Review the floor and stabilization assumptions separately. |
| Lemma 25.4 and Theorem 25.5 | Check the sum over lengths at each destination, the Cauchy factor over times, the two fourth moments, and the summation using $1/4<\kappa<1/2$. The mean bound assumes enough agreements by the chosen time after the cost of arrivals. |
| Lemma 25.6 and Theorem 25.7 | Check the path count at each scale, the bound on simple paths using the cubic maximum and the two simultaneous applications of the parity test. The diameter argument needs entry labels or escape. |
| Proposition 25.8 | Use the original common-deadline lists. Charge both orientations of each pair and both times for a pair used at both cutoffs. A large number of laps alone gives no upper bound on the number of such pairs. |
| Theorem 25.9 | Keep the full number of unfavorable or out-of-cutoff members through the expanded height, even at lower cuts. Use the component partition throughout. The quota threshold is always 17/50. The bound includes the diagonal. |
| Lemma 26.1 and Theorems 26.2–26.3 | Restrict a later common path to an earlier terminal vertex. Check the two different outside budgets and both orientations of every pair. Verify that only unfavorable members can vanish under restriction of a class and that contracted merger groups cannot split. |
| Theorem 26.4 through Proposition 26.6 | Check both signs of the odd-count difference. Doubling on a first-entry component requires the comparison starting integer to be off the cycle. Verify that a mark anywhere in a class excludes the whole class and that all relevant witnesses eventually appear. |
| Theorem 26.7 and §26.8 | Separate the two arrival lists from an entire component. Check the six-digit average, the split at the last freely counted block, the geometric tail and the last input below half the cutoff. The two explicit 72-bit integers have different stopping rules. |
| Proposition 26.8 and Lemma 26.9 | Distinguish exclusion at all heights from exclusion through the buffer. Verify fixed parity across first entry and the singleton exception to moving the initial two even steps. The last numerical table assumes the two price inputs. |
| Lemma 26.10 and Corollary 26.11 | Check the strict record condition, the periodic predecessor exception and the exact even valuation. The first image multiple of 64 at the example cutoff 2559 lies above the buffer. Verify the tail estimate on 53 consecutive terms. |
| Theorem 26.12 | Check the first failed interval for every odd parent and image against every chosen piece. At index zero the interval is closed. Later counts exclude the preceding radius. Check that restriction preserves the tested integers. |
| Proposition 26.13 | Distinguish the count of odd individuals at the two maxima from a count of selected labels. The horizon-97 example checks a finite choice only. |
| Proposition 26.14 | Compare each early repeat to its first visit. Check the small odd exceptions separately. The finite table is normalized by the interval length. The strict-prefix hypothesis belongs only to the conditional transfer. |
| Lemma 26.15 and Theorem 26.16 | Combine entry at zero and one before counting even runs that can admit a rival. At a failure use the previous threshold increase. Check all lost members of touched labels and the close endpoint inequality at $s=1$. |
| Theorem 26.17 | Count the inverse steps to the later comparison start. Check the first two forced doublings, the cases at offsets five and eight and the signed differences at the common value. The result makes no claim that every earlier contact uses this branch. |
| Theorem 27.1 | Verify the choice of one lag in every block of 53 positive integers before the pair is chosen. For a fixed lag, count incoming times at each target index. An integer can occur at several times. Check the three possible outcomes separately. |
| Corollary 27.2 | Verify the cubic bound on the population and the stopping rule. For each disagreement count only intervals containing it. Check both estimates for the ordered values, including multiplicity. In the example check the threshold at 234 and 235 disjoint intervals. |
| Corollary 27.3 | Verify that removing the exceptional times for the largest lag also covers all shorter lags. The growth ratios use a common initial time. Multiplying the ratios would count the same growth more than once. |
| Appendix A | Check the two limits on $B$ and $G_*$, the treatment of incomplete intervals, and the count of earlier odd inputs for each target. Theorem A.2 assumes a further bound on the multiplicity $\nu$. Check the twelve estimates for the parity counts before using its numerical table. |
| Section 28 | Check that the population argument required to produce a pair is stated separately from the restrictions on a proposed pair. No finite example or fixed observation time implies the open bound. |

## Reproducing the examples

Run from the repository paper directory.

```sh
make check
make bundle
python3 -B framework.py --sample 17 67
python3 -B framework.py --sample 72 199
python3 -I -B certify.py --sample 17 67 --height 3
```

- The singleton checks cover 7,315 and 27,405 integer quadruples, the two rational tail bounds and the first descents of all starting integers from 2 through $2^{20}$. The maximum descent time was 183. The direct comparison with ordered pairs and original parity cells covers 444 nonempty cases. Inverse enumeration recovers both translated lists after 0, 1, 2, 5 and 12 additional odd steps.
- At $t=17$, $X=67$ the finite comparison needs 25 arrivals. Without them it would require $62\le44$. Restricting the partners to the selected starting integers gives a sharp upper bound of $6692/1089$.
- At $t=72$, $X=199$, the zero quota of the group containing 293 at time 5 raises the squared lower bound from $25/121$ to $256/121$. This equals the observed weight.
- For $t=28$, $V=501$, the missing-label estimate counts 60 edges and 59 targets. Removing the correction term would require $699\le656$. The graph tests check the correction product on every exceptional member in the tested lists. They check all smaller cutoffs of four certified maxima.
- At $t=17$, there are 79,967 neighboring mismatches in the full period of 131,072 positions. The number of marked left endpoints below 67 with a different neighboring label is 10, against a lower bound of 8.
- The contact tests compare 704 local inverse searches with the full graph, verify the common merger recursion on all 105 binary trees with five labeled leaves, and independently count unexposed labels through 500 on the ordinary cycle. The two high starting integers reach one at steps 477 and 600.
- The two counts of the 104-step words agree at 162202708832699892071740723488. The checks of the later comparison enumerate unpruned inverse lists for 32 choices of run lengths and verify the three sharp examples by following both paths.
- The checks for Section 27 and Appendix A include 21,350 inequalities for nested intervals, 3,484 observation windows, 23,480 weighted comparisons, 202 blocks of lags and 54 computations on pairs. The test at the example boundary gives $(17,235)$.
- The file `test_illustrations.py` checks the numerical examples in the 15 figures and the threshold in Corollary 27.2.

The ZIP built by `make bundle` contains `main.tex` and an `anc/` directory with instructions and 28 Python files. Extract it in an empty directory. Compile `main.tex` with pdfLaTeX three times and run the commands in `anc/README.md` from `anc/`.

The local build and the independent build from the extracted archive reproduced the same 133-page PDF byte for byte in the same TeX environment. The final pass had no unresolved references or typesetting warnings. All 112 unit tests passed in both locations. The entropy calculations use a numerical tolerance. The joint examples and the thresholds in Section 27 use integers or rational arithmetic. These computations check finite examples. The paper has no Lean formalization.

## Literature and attribution

The manuscript contains its own definitions and proofs. A reader can use the following comparisons to check its scope.

- For the background on iteration, inverse trees and arithmetic restrictions, see [Lagarias](https://doi.org/10.1080/00029890.1985.11971528), [Applegate and Lagarias](https://doi.org/10.1080/10586458.1995.10504321), [Krasikov and Lagarias](https://arxiv.org/abs/math/0205002) and [Monks et al.](https://arxiv.org/abs/1204.3904).
- For existing work on meetings of trajectories, compare the definition of a common label and the choice of starting integers with [Elia and Tucker](https://arxiv.org/abs/1511.09141), [Petojević and Tamura](https://arxiv.org/abs/2611.39424), [Beale](https://arxiv.org/abs/2612.31375) and [the manuscript by u/cassian_mahler](https://rstation.ai/problems/collatz/papers/287/v1). The authors make no claim of priority for the idea of synchronization.
- In Section 23.8 compare [Said Duran, Corollary C](https://zenodo.org/records/23003524) and [Leen, Theorem A](https://zenodo.org/records/23268751) with the estimate needed for a truncated interval of marked integers. A result on a whole period leaves the proportion inside the selected interval to be determined.
- Check the populations and quantifiers used in [Tao](https://arxiv.org/abs/1909.03562) and in [Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/pdf/2611.00033v1) when comparing almost-all results or sums of reciprocals with the present argument.

The [project history](README.md#research-history-and-open-work) records the origins of calculations for collaborators. For attribution, the fixed-time version in Section 23 draws on [the first-entry analysis](https://research-crafter.com/p/collatz/map?step=N7581) and [the comparison at smaller cutoffs](https://research-crafter.com/p/collatz/map?step=N7587). Check credit for contributions with the authors before release.

## Before submission

- [ ] Have an independent mathematical reader record the version, objections and resolutions.
- [ ] Obtain approval from all four authors for the proofs, attributions, author order, correspondence address, acknowledgment of AI assistance and final text.
- [ ] Agree on the submission category and license. Confirm permission to distribute the ancillary code.
- [ ] Rebuild the approved source and check the preview, all four names, equations, figures, references and ancillary files. See the [TeX instructions](https://info.arxiv.org/help/submit_tex.html) and [ancillary file instructions](https://info.arxiv.org/help/ancillary_files.html).
