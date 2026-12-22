# Synchronized pairs in the Collatz map

[Read the paper](main.pdf) · [TeX source](main.tex) · [Run an example](pairs.py) · [Check the calculations](verify.py) · [Project guide](https://research-crafter.com/p/collatz/docs/W1244#block-42b2532ffd8d)

**Working draft 0.2, 23 December 2026.** The arguments await independent proof review. The upper bound for convergence is open. A finite computation checks examples. It cannot certify the general theorems.

## The question

A residue bias at several ages might come from different integers each time. How much of the bias survives if the same integers have to pay for every merger along their histories?

We mark starts still outside the trivial cycle at a deadline $t$. Two starts synchronize when they reach the same value at the same age with the same number of odd departures. We count ordered synchronized pairs, including equal starts. For the least height $X$ maximizing $C(X)/X^3$, write $C=C(X)$, let $N$ be the number of marks through $X$, and put $M=C/N$. The maximum controls counts both below and above $X$.

Through $Y=\lfloor(3X+1)/2\rfloor$, starts congruent to two modulo three have odd predecessors through $X$. Charge their excess above a share of $17/50$ against **all** starts through $Z=\lfloor501Y/500\rfloor$. The proportional rule in §2 assigns a decreasing weight to each start. The final pair weight $R$ includes the diagonal. The 34% parameter sets the price of a group. It has no interpretation as a probability of convergence.

A permanent miss would confine $X$ to a finite interval and eventually freeze the whole partition. Then the number of next-step arrivals through $X$ is zero and §3 gives $R>0.0009C$. A matching upper at arbitrarily late deadlines would exclude both nontrivial cycles and escape. **The paper does not establish that upper.**

## Find the relevant estimate

Each section occupies its own numbered page. The two directions in the middle rows of the table use the same increasing pair $(a,b)$ with $a<b$.

| If the obstacle is… | Use | Check before applying |
|---|---|---|
| Choosing the population or transferring a 34% result | §§2–3, 9 | Keep the cutoff fixed in the one-step identity. Low shifted overlap strengthens the lower bound only with the stated arrival control. |
| Too few partners from a smaller start | §§4–8, equation (16) | Count displacements at **first** agreement. Retain the loss in allocation on both paths under the same probability law. |
| A bounded mean or mainly diagonal mass | §§6, 10 | Last-step first meetings cost a boundary term. With both boundaries zero and $M\le6/5$, individual histories alone contribute more than $0.00564C$. |
| Counting cancellations twice | §11 | Choose either the signed changes or the final child products. Each gives the same $R$. |
| Many dates entering the same larger start | §§12–14 | Choose one representative per date for the reciprocal sum. A periodic endpoint incurs the explicit repetition factor $L_b$. |
| Needing a sharper estimate on nearby starts | §§15–16 | Charge first crossings and the full arrival energy $E_n$ through $Z$ before using the parity count. |
| Reusing a later merger to pay for earlier pairs | §§17–19 | Replay the four-start failure. Theorem 16 leaves an explicit family of dates for an earlier cover. |
| Overlapping windows or alternative tests | §20 | Charge each code once. A minimum requires all listed bounds to apply to that code. |
| Checking inputs, constants and provenance | §21 | The project write-ups are credited where used. The proof drafts and finite data have different review needs. |

### How to read the exponents

In a family with $M$ growing, $X\ll M^\xi$ and nonperiodic receiving endpoints, fix $s=0.95$. Write $u_{bh}$ for the incoming weight at larger start $b$ at first meeting date $h$. For any fixed $\varepsilon>0$, dates with $u_{bh}\le M^{p-\varepsilon}$ carry $o(C)$ **in total** for the exponents below. The second column uses §14. The third also needs the boundary energy $E_n=o(C)$ of §15. The last column is rounded down.

| Assumed $\xi$ | Direct $p$ | With early descents charged |
|---|---:|---:|
| 1.150 | 0.85750 | 0.90754 |
| 1.185 | 0.82425 | 0.87429 |
| 1.228 | 0.78340 | 0.83344 |

For periodic endpoints test $L_bu_{bh}$ instead. These are thresholds for **incoming weight per date**. They leave heavy dates uncontrolled. The crude bound for $K_s$ in §13 is about $1.94\times10^{25}$ at this $s$. For a fixed finite population, use measured sums and the explicit errors. A fixed permanent miss cannot be assumed to furnish a sequence with $M$ growing.

## Reproduce and explore

Use Python 3.9 or newer with its standard library. From this directory run

```sh
python3 -B verify.py
python3 -B pairs.py --deadline 14 --trial 81 --screen 4 2
python3 -B pairs.py --deadline 72 --trial 199 --anchor 299
python3 -B pairs.py --deadline 32 --through 2017 --anchor 1814
```

- `--trial` chooses a starting point for the exhaustive peak search. It does not fix the answer. The search uses an exact bound on the remaining tail and stops with an error if the required scan exceeds `--limit` (default 500,000). A trial must include at least one mark.
- `--through` sets $Y=Z$ to the supplied window. It gives no maximizing claim. Use this mode for local tests of group prices or chronological arguments.
- `--screen N Q` counts starts whose rescaling first reaches $Q$ in the first $N$ steps. It reports the ordered pair loss and boundary energy separately. They may overlap.
- `--anchor` gives a larger start. Compare `candidate_dates` and their `pre_contact_upper` with `dates` carrying final weight. `interval_uppers_by_age` bounds the square of the total incoming weight using the actual date masses as in §17.
- JSON rationals are strings. The tool retains histories and all age partitions in memory. Keep windows small. For the certified search only the final peak window needs these partitions.

The first peak example has $X=81$, $C=69$, and 99 pairs touching removed starts through $Z$, out of 143 there. The second has $X=199$, $C=28$ and $R=256/121$. In the third, the final dates at 1814 are 16, 25 and 28. Only 28 has a pre-contact upper above one half. Test output also covers a false rectangle replacement with ratio $539/160$.

`make check` runs the calculations. `make pdf` builds twice with pdfLaTeX, checks the log and refreshes [main.pdf](main.pdf). Use a TeX Live installation with NewTX, TikZ and the packages listed in [main.tex](main.tex). `make` runs both targets. The repository's Lean check covers the Lean library. This paper is written in ordinary mathematics.

## Open work with a concrete deliverable

| Problem | A useful contribution | Earlier obstacle |
|---|---|---|
| Heavy dates | Bound the total cost of the groups left by (31) on the original starts. A counterexample to a proposed charge is equally useful. | [W4162](https://research-crafter.com/p/collatz/docs/W4162) shows why a later group price can be too small. [W4170](https://research-crafter.com/p/collatz/docs/W4170) handles a particular cover across grids. |
| Same integer across windows | Prove that a lower bound on reciprocal height or a restriction on incoming parents persists on a specified set of weighted pairs. | [W4217](https://research-crafter.com/p/collatz/docs/W4217) and [W4219](https://research-crafter.com/p/collatz/docs/W4219) make visit and parent restrictions explicit. Their use still needs a quantitative exclusion. |
| Sparse and periodic cases | Improve the count of unique favorable members, or bound the multiplicity of appearances before first contact on a cyclic path. | [W4176](https://research-crafter.com/p/collatz/docs/W4176) uses different grouping. Dropping odd counts changes the population. |
| Transferring a stronger lower bound | Compare both measures on common labels, including omissions, arrivals and differences of weights. | [W4192](https://research-crafter.com/p/collatz/docs/W4192) uses translated tests. Its numerical lower bound cannot simply replace §3. |
| Signed cancellation | Control the restricted sum with its actual multiplier or quantify the price of passing to a larger support. | [W3943](https://research-crafter.com/p/collatz/docs/W3943) identifies an exponential loss even with actual continuation. |

## Contribute a result

A single corrected inequality, failed test or reproducible example is useful. Start from the [project convention](https://research-crafter.com/p/collatz/docs/W1244#block-42b2532ffd8d) and link the closest earlier work. A short contribution can use these five lines.

```text
Statement or page affected
Exact starts, weights, deadline, first meeting and cutoff
What improves or fails, by how much, and under which assumptions
Proof or replay command, expected output and strongest counterexample tested
Map link, remaining cases and review status
```

For an example add an assertion to [verify.py](verify.py). For a proof change update [main.tex](main.tex), rerun the checks, rebuild the PDF and update the guide if a hypothesis or section number changed. Open a focused PR linking the map record. If the argument is incomplete, record the gap as a question on the map. Keep the original evidence visible when a proposed bound fails.
