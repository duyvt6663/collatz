# Review of Synchronized pairs in the Collatz map

Version 1.0, candidate 2, 23 December 2026. [Full paper](main.pdf) · [TeX](main.tex) · [Computational guide](ancillary.md) · [Joint comparison](framework.py)

**Submission plan.** One self-contained manuscript with the computational material in `anc/`. The 14-page [persistence paper](preprint.pdf) from candidate 1 is a shorter reading option. It is outside the submission archive. The full text keeps Sections 2–20 of the research draft, adds the newer proofs in Sections 21–23 and is extended here by Sections 24–26. Section 27 describes the finite checks.

**Review status.** Independent mathematical review, approval from all authors and an arXiv submission are outstanding. The manuscript proves implications from several proposed upper bounds. It leaves the upper bounds at arbitrarily late times open. Problem 23.5 is one formulation of that gap. The numerical examples cannot establish a uniform loss.

## Questions for a mathematical reader

| Location | What to check |
|---|---|
| Sections 2–4 | Check which starts are marked, which labels merge, the normalization by $C$ and the diagonal. In Theorem 4.2 check that a negative merger after first meeting reduces both members' weights. Corollary 2.2 uses a bounded cutoff for a putative permanent miss. |
| Sections 5–11 | Verify the admissible displacements and both orientations. Check the treatment of repeated values on cycles and the eligibility of each part in the cover. In Section 11 the original denominator is the entire group through $Y$. |
| Sections 12–16 | Check the distinction between reusable and disjoint demands. The common allocation must obey the original capacities at every containing group. Identify any finite comparison being used without a lower bound on the covered squared weight. |
| Sections 17–18 | The same rivals must be deleted throughout a path. Check the scope of conditional frequency assumptions and the signed comparison at a changing cutoff. |
| Sections 19–20 | Recheck the ordering of the starts, the reduction to three free indices, and the tests on all 131,124 short prefixes. The sharp bound assumes an initial segment. A proof allowing arbitrary deletions would require new input. |
| Sections 21–22 | Check the two thresholds at equality, the injection obtained by deleting a block of even steps, the use of original parity denominators, and survival in the norm estimates. In Proposition 22.1 allow signed integers after translation until positivity has been proved. The examples concern different starts as the deadline varies. |
| Theorem 23.1 | Distinguish labels of parents at time $t$ from labels of their images at $t-1$ and $t$. Sum the lower bounds inside each final label before squaring. Verify the weight lost to arrivals and the floor in the off-diagonal estimate. Check the time at which partner quotas apply. |
| Theorem 23.3 | Each vertex has at most one outgoing edge. Several paths can enter the same vertex. Check disjoint lists, the tail estimate using the original maximizing height, and both subtractions in (23.7). Corollary 23.4 gives a disjunction. The exceptional contribution is still uncontrolled. |
| Proposition 23.6 | Compare the full dyadic period with a truncated interval of marked left endpoints. The full-period result does not by itself control the maximizing interval. |
| Section 24 | Check the unchanged frequency denominator after halving, the deficit and the height floor. Review first-entry labels, including short singletons, separately from common late deadlines. See [N7594](https://research-crafter.com/p/collatz/map?step=N7594). |
| Proposition 25.1 and Theorem 25.2 | Check the two directions of projection separately. One source determines one destination at a fixed date and odd count. In the reverse direction, first-entry labels after entry can cost a factor of the date plus one. The collisions in §25.9 use complete lists. |
| Corollary 25.3 | Count distinct labels supplying a passing parent at each cutoff. Verify the indicator payment and the geometric discount for each smaller cutoff. Review the floor and stabilization assumptions separately. |
| Lemma 25.4 and Theorem 25.5 | Check the sum over lengths at each destination, the Cauchy factor over dates, the two fourth moments, and the summation using $1/4<\kappa<1/2$. The mean bound assumes enough agreements by the chosen date after the cost of arrivals. |
| Lemma 25.6 and Theorem 25.7 | Check the path count at each scale, the bound on simple paths using the cubic maximum and the two simultaneous applications of the parity test. The diameter argument needs entry labels or escape. |
| Proposition 25.8 | Use the original common-deadline lists. Charge both orientations of each pair and both dates for a pair used at both cutoffs. A large number of laps alone gives no upper on the number of such pairs. |
| Theorem 25.9 | Keep the full number of unfavorable or out-of-cutoff members through the expanded height, even at lower cuts. Use the component partition throughout. The quota threshold is always 17/50. The bound includes the diagonal. |
| Lemma 26.1 and Theorems 26.2–26.3 | Restrict a later common path to an earlier terminal vertex. Check the two different outside budgets and both orientations of every pair. Verify that only unfavorable members can vanish under restriction of a class and that contracted merger groups cannot split. |
| Theorem 26.4 through Proposition 26.6 | Check both signs of the odd-count difference. Doubling on a first-entry component requires the comparison start to be off the cycle. Verify that a mark anywhere in a class excludes the whole class and that all relevant witnesses eventually appear. |
| Theorem 26.7 and §26.8 | Separate the two arrival lists from an entire component. Check the six-digit average, the split at the last freely counted block, the geometric tail and the last input below half the cutoff. The two explicit 72-bit integers have different stopping rules. |
| Proposition 26.8 and Lemma 26.9 | Distinguish exclusion at all heights from exclusion through the buffer. Verify fixed parity across first entry and the singleton exception to moving the initial two even steps. The last numerical table assumes the two price inputs. |

## Finite checks

Run from the repository paper directory.

```sh
make check
make bundle
python3 -B framework.py --sample 17 67
python3 -B framework.py --sample 72 199
python3 -I -B certify.py --sample 17 67 --height 3
```

The standalone archive at `.build/synchronized-pairs-source.zip` contains `main.tex`, the computational guide and 23 Python files. After extracting it into an empty directory, compile with pdfLaTeX up to three times until the contents and references stabilize. In `anc/`, run the commands in `README.md`. Python 3.9 or later with the standard library is sufficient.

- For the original candidate 2 before the proposed extension, the full build and the isolated build both passed the 49 tests and reproduced the same 76-page PDF byte for byte in the local TeX environment. All references resolved and the last pass had no overfull boxes.
- The singleton checks cover 7,315 and 27,405 integer quadruples, the two rational tail bounds and the first descents of all starts from 2 through $2^{20}$. The maximum descent time was 183. The direct comparison with ordered pairs and original parity cells covers 444 nonempty cases. Inverse enumeration recovers both translated lists after 0, 1, 2, 5 and 12 additional odd steps.
- At $t=17$, $X=67$ the finite comparison needs 25 arrivals. Without them it would require $62\le44$. Restricting the partners to the selected starts gives a sharp upper bound of $6692/1089$.
- At $t=72$, $X=199$, the zero quota of the group containing 293 at time 5 raises the squared lower bound from $25/121$ to $256/121$. This equals the observed weight.
- For $t=28$, $V=501$, the missing-label estimate counts 60 edges and 59 targets. Removing the correction term would require $699\le656$. The graph tests check the correction product on every exceptional member in the tested lists. They check all smaller cutoffs of four certified maxima.
- At $t=17$, there are 79,967 neighboring mismatches in the full period of 131,072 positions. The number of marked left endpoints below 67 with a different neighboring label is 10, against a lower bound of 8.
- The contact tests compare 704 local inverse searches with the full graph, verify the common merger recursion on all 105 binary trees with five labeled leaves, and independently count unexposed labels through 500 on the ordinary cycle. The two high starts reach one at steps 477 and 600.

The earlier entropy checks use a numerical tolerance. The new joint examples, finite inequalities and endpoint comparisons use integers or rational arithmetic. The manuscript has no Lean formalization. The repository's Lean check covers its existing formal library.

## Research context and attribution

The source of the mathematical arguments is the full manuscript. The [project history](README.md#research-history-and-open-work) points to earlier calculations for researchers. The missing-label comparison adapts Solver 11's [first-entry analysis](https://research-crafter.com/p/collatz/map?step=N7581) and the team's [smaller-cutoff comparison](https://research-crafter.com/p/collatz/map?step=N7587). The paper proves a fixed-time version with explicit arrival and correction terms. Sections 24–26 make separate statements on components. The first-entry labels can differ from the labels at a common deadline.

Section 1 discusses inverse trees, coalescence and almost-all results. Section 23.8 compares [Said Duran, Corollary C](https://zenodo.org/records/23003524) and [Leen, Theorem A](https://zenodo.org/records/23268751) with the finite population. There is no claim of priority for synchronization. Confirm the literature comparison and attribution before submission.

## Before public submission

- [ ] Obtain an independent mathematical reading. Record the version reviewed, objections and resolutions.
- [ ] Have all authors check the mathematics, references, acknowledgments, author order, correspondence address and description of AI assistance. Confirm consent to the final text, submission and license.
- [ ] Rebuild the exact approved source and inspect the submission preview, including the ancillary files. See the [TeX instructions](https://info.arxiv.org/help/submit_tex.html) and [ancillary file instructions](https://info.arxiv.org/help/ancillary_files.html).
