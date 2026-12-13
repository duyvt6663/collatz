# W09 direction 1: residue-aware recount of the N13 cycle bound

## In plain words

The N13 cycle lemma tries to rule out short Collatz cycles by counting how much certain "cheap" steps can save relative to a baseline, with an error term called the deficit. The task was to see whether remembering the last few binary digits (the residue modulo a power of two) of the current number would force more parity choices to be impossible, reduce that deficit, and lower the resulting cycle-minimum constant below the verification frontier. It does not: after adding exact residue tracking for `k = 12, 16, 20, 24, 28, 32`, every retained path and every terminal count is unchanged, so `c(k)` stays at about `28,954.39`, the same as with tracking switched off. Moreover, even if the deficit were zero, this particular N13 inequality still has an absolute floor of about `28,769.38`, so this route cannot reach the target `2,075`. This is a documented no-go for this route; it is not a statement about the Collatz conjecture itself.

## Exact numbers and where they came from

Baseline validation was run with:

```bash
cd experiments/w09-cycle-residue
python3 residue_recount.py --k 0 --compare
```

and is also saved in `out/baseline.txt` and `out/k0_off.json`:

- intervals processed: `45`
- retained paths: `61,132,963,477`
- sum of `(70 - c)` over retained paths: `348,599,825,902`
- `W` part: `217,235,437,728`
- deficit: `348,599,825,902 + 217,235,437,728 = 565,835,263,630`
- published deficit match: `True`
- exact integer lower bound on `U`: `0.066956985394950146881210423478995605112513399219134392597754847207786966453253100`
- cycle-minimum constant in `M < c*2^60`: `28954.385507078928763064719234129236834069364650158276401538210722883054517654166`
- zero-deficit floor of this N13 inequality, from `zero_deficit_floor()` in `residue_recount.py`: `28769.381564266637117077013793746150305152234821345273792425922336034919005730372`

The full residue run and table were produced by:

```bash
cd experiments/w09-cycle-residue
./run_all.sh
```

The machine-readable and member-facing outputs are `out/k{0,12,16,20,24,28,32}.json`, the matching `out/k*.txt` files, `out/c_table.csv`, and `out/c_table.md`. The table below reproduces `out/c_table.md` from that logged run:

| k | tracking | deficit | retained paths | c(k) | run time (s) | peak RSS (KiB) | matches 565835263630 | state histograms match |
|---:|:---:|---:|---:|---:|---:|---:|:---:|:---:|
| 0 | off (baseline) | 565835263630 | 61132963477 | 28954.385507078928763064719234129236834069364650158276401538210722883054517654166 | 0.323664 | 13488 | True | True |
| 12 | on, k=12 | 565835263630 | 61132963477 | 28954.385507078928763064719234129236834069364650158276401538210722883054517654166 | 0.709263 | 13472 | True | True |
| 16 | on, k=16 | 565835263630 | 61132963477 | 28954.385507078928763064719234129236834069364650158276401538210722883054517654166 | 0.723272 | 13492 | True | True |
| 20 | on, k=20 | 565835263630 | 61132963477 | 28954.385507078928763064719234129236834069364650158276401538210722883054517654166 | 0.841274 | 13468 | True | True |
| 24 | on, k=24 | 565835263630 | 61132963477 | 28954.385507078928763064719234129236834069364650158276401538210722883054517654166 | 0.707524 | 13460 | True | True |
| 28 | on, k=28 | 565835263630 | 61132963477 | 28954.385507078928763064719234129236834069364650158276401538210722883054517654166 | 0.728745 | 13468 | True | True |
| 32 | on, k=32 | 565835263630 | 61132963477 | 28954.385507078928763064719234129236834069364650158276401538210722883054517654166 | 0.723635 | 13468 | True | True |

The invariance check was state-by-state, not only aggregate: `run_recount()` in `residue_recount.py` compares the complete terminal `(height, cost)` multiplicity histogram of the residue-aware DP against the baseline DP on every one of the 45 intervals. All matched (`all_terminal_state_histograms_match_baseline: true` in every JSON file). Terminal-state visits were `9,515` and the peak number of DP states in one interval was `235`; these were also unchanged. No result for `k` beyond `32` was run.

The test suite was run with:

```bash
cd experiments/w09-cycle-residue
python3 -m unittest -v test_residue_recount.py
```

Its logged output is `out/tests.txt`: `4` tests ran in `5.061s`, all `OK`. The tests check the exact reviewed deficit, the full-recount invariance for every requested `k`, agreement of residue-aware and baseline DPs on small windows against brute force, and that each positive exponent sequence has exactly one odd starting class modulo `2^(s+1)`.

The stop rule is met: the improvement per 4-increment of `k` is `0%` (far below `5%`), and `c(k) = 28954.38...` is above `4,000`. Success (`c(k) <= 2075`) was not reached; in fact the zero-deficit floor `28769.38...` already rules out this specific N13 inequality as a route to `2075`.

## Dead ends

- **Residue tracking does not prune the N13 window DP.** Each finite exponent sequence already has exactly one compatible odd starting residue class modulo `2^(s+1)`, where `s` is its total number of divisions; tracking low bits reorganizes the counting but cannot eliminate an exponent sequence that the baseline accepts. The implementation therefore reports identical deficits and identical terminal histograms for every tested `k`. The extension was validated rather than used to claim an improvement.
- **This N13 deficit inequality cannot reach the target even with a zero deficit.** With deficit `0`, the same formula gives a floor of `28769.381564266637117077013793746150305152234821345273792425922336034919005730372`, which is above both `4,000` and `2,075`. Lowering the deficit within this inequality is therefore not enough; a different formulation or bound would be needed.
- **Hercher's paper was not read or rerun.** An attempted fetch from `cs.uwaterloo.ca` returned HTTP `403 Forbidden`. The Hercher reference in this report is only the context supplied by the project review and task; no claim about Hercher's numbers is independently verified here.
- **No `k` beyond `32` was attempted.** The stop condition was already met and the structural floor makes further `k` values uninformative for this inequality.

## Caveats

- This is a no-go for the specific N13 "windowed cost-deficit" route, not a result about Collatz and not evidence for or against the conjecture.
- The residue state is a compressed, uniform-class representation. It faithfully tracks which parity continuations are possible and reproduces the baseline exactly, including the full terminal histograms, but it is not a reimplementation of Hercher's residue-class search and does not test whether a different residue-based formulation could improve the bound.
- The constant `c(k)` is computed with exact integer arithmetic for the decisive counts and `Decimal` logarithms at 80-digit precision for the final transcendental expression. It is not an exact rational number.
- Run times and peak RSS are single-machine measurements from the logged `./run_all.sh` run; they can vary between runs. The table uses the values saved in `out/c_table.md`.
- The external verification frontier `2075*2^60` (Barina) and the Hercher improvement factor were taken from the task and review context; neither external computation was rerun here.
- The stop-rule wording supplied in the task prompt was clipped after "improves les..."; the concrete condition used was the stated "levels off above 4,000" condition, which is decisively satisfied.

## Project context used

- `README.md` and `docs/campaign-playbook.md` for the project's claim-status rules and work conventions.
- `experiments/reviews/review-N13-cycle-lemma.md` for the referee's verdict on N13, the `28,955*2^60` target, the `2,075*2^60` verification frontier, and the Hercher comparison.
- `experiments/reviews/n13-recount/recount.py`, its test file, and its logged output for the independent baseline DP, the `565,835,263,630` deficit, and the `28,954.39` constant.
- `experiments/pilot-cycles-3/source/N13.md` for the N13 lemma, its window intervals, transition costs, and deficit inequality.
- The task background's statements about Hercher (J. Integer Sequences 2023, Theorem 27 / Corollary 29) and Barina's verification frontier were used only as supplied context and were not independently rerun.
