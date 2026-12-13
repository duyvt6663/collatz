# pilot-sat-1: mixed binary-ternary rewriting checked on all \(n<10^4\)

## Plain-language summary

I implemented a reconstructed version of the Yolcu-Aaronson-Heule mixed binary-ternary rewriting idea for Collatz. The paper itself could not be fetched: every network route I tried from this sandbox returned HTTP 403, so the rule table below is a reconstruction from my knowledge of the mixed binary/ternary pair-conversion construction, **not** a verified transcription of arXiv:2105.14697. A number is written as a mixed binary/ternary digit string; one macro-rewrite applies one ordinary Collatz step, and the six pair rules convert the intermediate ternary-phase digits back to the binary-phase representation. I ran this on every integer \(n=1,\ldots,9999\). All **9,999** runs reached the normal form for 1, and every run used exactly the same number of macro-steps as the ordinary Collatz orbit; there were **0 mismatches**. The longest run was **261 steps at \(n=6171\)**. An independent re-check repeated all **849,637** one-step conversions from the Collatz orbit values using a separate script and found **0 failures**. This is a finite computer check of a reconstructed rewriting system; it says nothing about the Collatz conjecture in general.

## What was implemented

The working representation is stored least-significant digit first. The B (binary-phase) place values are

\[
P_B=1,2,6,12,36,72,\ldots,
\qquad P_B[i]=6^{\lfloor i/2\rfloor}\cdot(1\text{ if }i\text{ even, else }2),
\]

with digit bases \(2,3,2,3,\ldots\). The intermediate T phase has place values

\[
Q_T=1,3,6,18,36,108,\ldots,
\qquad Q_T[i]=6^{\lfloor i/2\rfloor}\cdot(1\text{ if }i\text{ even, else }3),
\]

with digit bases \(3,2,3,2,\ldots\). The two branch rules are the two Collatz branches:

- `B0 -> T`: even \(n\), drop the low binary 0, giving \(n/2\) in the T phase.
- `B1 -> T11`: odd \(n\), insert a low 1, giving \(3n+1\) in the T phase.

The six pair-conversion rules are

| rule | T pair | B pair | checked value identity |
|---|---|---|---|
| R3 | `T00` | `00T` | \(0=0\) |
| R4 | `T01` | `11T` | \(3=3\) |
| R5 | `T10` | `10T` | \(1=1\) |
| R6 | `T11` | `02T` | \(4=4\) |
| R7 | `T20` | `01T` | \(2=2\) |
| R8 | `T21` | `12T` | \(5=5\) |

For a pair at positions \(2k,2k+1\), the identity is

\[
aQ_T[2k]+bQ_T[2k+1]=(a+3b)6^k
=(c+2d)6^k=cP_B[2k]+dP_B[2k+1].
\]

The three normalization rules in the implemented strategy are: pad an odd-length T word with a most-significant 0 (`R9`), remove redundant most-significant 0 digits (`R10`), and change the T phase marker back to B (`R11`). Stop when the B digits are `[1]`, the normal form for 1. This is an 11-rule-family deterministic normalizing strategy; see the caveat about the exact paper syntax below.

The code is `experiments/pilot-sat-1/mixed_binary_ternary.py`; it includes an assertion that each of the six pair-value identities holds and checks the branch identities for all \(n<10^4\).

## Exact numbers and how they were produced

Main command (run from `/home/lush/work`):

```bash
python3 experiments/pilot-sat-1/mixed_binary_ternary.py \
  --limit 10000 --out-dir out/pilot-sat-1 --trace-n 27 \
  | tee out/pilot-sat-1/run.log
```

Independent re-check command:

```bash
python3 experiments/pilot-sat-1/recheck.py out/pilot-sat-1 \
  | tee out/pilot-sat-1/recheck.log
```

The simulator exited 0; the re-check printed `"RECHECK_PASS": true` and exited 0.

| Quantity | Exact value | Source file / command |
|---|---:|---|
| Values tested | 9,999 (\(n=1,\ldots,9999\), i.e. \(n<10^4\)) | `out/pilot-sat-1/summary.json` field `n_tested`; CSV row count |
| Runs reaching the normal form for 1 | 9,999 | `summary.json` field `normal_form_reached` |
| Mismatches | 0 | `summary.json` field `mismatches`; `mismatch_details` is empty |
| Sum of macro-steps over all runs | 849,637 | `summary.json` field `total_macro_steps`; recomputed from `rewriting_runs.csv` |
| Sum of ordinary Collatz steps over all runs | 849,637 | `summary.json` field `total_collatz_steps` |
| Maximum macro-step count | 261, at \(n=6171\) | `summary.json` field `max_macro_steps`; row `6171` in `rewriting_runs.csv` |
| Maximum ordinary Collatz step count | 261, at \(n=6171\) | `summary.json` field `max_collatz_steps`; row `6171` in `rewriting_runs.csv` |
| Maximum raw rule-family uses in one run | 2,095, at \(n=6171\) | `summary.json` field `max_raw_rule_uses` |
| Sum of raw rule-family uses over all runs | 5,927,231 | `summary.json` field `total_raw_rule_uses`; recomputed from CSV |
| Maximum B/T digit-string length seen | 20 digits, at \(n=9663\) | `summary.json` field `max_word_len_digits` |
| Six pair-value identity failures | 0 of 6 | `summary.json` `pair_identity_checks` |
| B encoding round-trip failures on \(1..9999\) | 0 | `summary.json` `branch_identity_checks.b_roundtrip_failures` |
| Even-branch value failures on \(1..9999\) | 0 | `summary.json` `branch_identity_checks.even_branch_value_failures` |
| Odd-branch value failures on \(1..9999\) | 0 | `summary.json` `branch_identity_checks.odd_branch_value_failures` |
| Independent one-step conversions checked | 849,637 | `out/pilot-sat-1/recheck.log` field `one_step_checks` |
| Independent one-step failures | 0 | `recheck.log` field `one_step_failures` |
| Independent CSV rows checked | 9,999 | `recheck.log` field `csv_rows_checked` |
| Independent step-count failures | 0 | `recheck.log` field `step_count_failures` |
| Elapsed time, main run | 6.662 s | `summary.json` field `elapsed_seconds` |
| Python / platform | 3.13.17 / linux | `summary.json` fields `python`, `platform` |

The CSV header is `n,status,collatz_steps,macro_steps,raw_rule_uses,max_word_len`; `wc -l out/pilot-sat-1/rewriting_runs.csv` gives 10,000 lines (header plus 9,999 data rows). Every data row has `status=ok` and identical `collatz_steps` and `macro_steps`. Row \(n=27\) has 111 macro-steps; `out/pilot-sat-1/trace_n27.txt` shows all 111 steps, each with the matching ordinary Collatz value, and ends with `normal form reached: digits=[1] value=1`.

Aggregate rule-family counts from `summary.json`:

| Rule | Uses |
|---|---:|
| R1 `B0 -> T` | 567,621 |
| R2 `B1 -> T11` | 282,016 |
| R3 `T00 -> 00T` | 314,936 |
| R4 `T01 -> 11T` | 370,360 |
| R5 `T10 -> 10T` | 684,058 |
| R6 `T11 -> 02T` | 701,061 |
| R7 `T20 -> 01T` | 716,713 |
| R8 `T21 -> 12T` | 584,972 |
| R9 pad odd T word | 526,951 |
| R10 trim redundant 0 | 328,906 |
| R11 `T -> B` | 849,637 |

`R10` counts each trimmed zero and `R9` counts each padded conversion, so these are rule-family firings, not Collatz steps.

## Dead ends

- **The paper could not be read.** I tried `https://export.arxiv.org/abs/2105.14697`, `http://export.arxiv.org/abs/2105.14697`, `https://r.jina.ai/http://arxiv.org/abs/2105.14697`, the Semantic Scholar API, and a Google search through Python's `urllib`. All failed at the sandbox proxy with HTTP 403. I therefore did not verify the exact 7-symbol/11-rule transcription, only the reconstruction described here.
- **A literal one-marker local rewrite was not made consistent in the time available.** I first tried to run the pair rules `Txy -> uvT` as local string rewrites with one moving marker. That produces the converted digits on the left of the moving marker, while the next branch rule needs the B digits in a position where the low digit can be inspected; I could not close that phase-rotation with a small local rule set. A follow-up attempt with a fixed end marker also left the phase marker at the wrong end. The committed simulator therefore applies the six pair rules in a deterministic conversion pass over the digit word rather than pretending to have recovered the paper's exact local rewrite syntax.
- **An early T-weight mistake gave a loop.** A first draft used an incorrect T place-value sequence and mishandled the most-significant padding zero, so even \(n=2\) did not reach the normal form and the word grew without bound. I discarded that draft and re-derived the T weights from \(Q_T[i+1]=3P_B[i]\) for the odd branch and \(Q_T[i-1]=P_B[i]/2\) for the even branch. The corrected identities pass for all tested \(n\).
- **I did not attempt the paper's SAT/matrix-interpretation termination search.** That is a different component of Yolcu-Aaronson-Heule and is outside this pilot task. It is not run here.

## Caveats

- **The rule table is reconstructed, not transcribed.** The paper was inaccessible. The mixed binary/ternary encoding and the six pair rules are standard-looking and internally value-checked, but the exact paper rules, symbol names, padding convention, marker handling, and normal-form rules may differ from this implementation.
- **The check is finite.** It covers \(n=1,\ldots,9999\) only. It contains no statement about all integers and no result about the Collatz conjecture.
- **One macro-step = one Collatz map step.** The raw rule-usage counts are not Collatz steps; they count the pair conversions, padding, trimming, and phase changes used to implement one macro-step.
- **The normal form is the B digit list `[1]`.** For \(n=1\) the simulator starts there with zero macro-steps.
- **`max_word_len_digits` counts digit symbols only**, not phase markers, and includes intermediate T words. It is not a raw character count of a literal paper encoding.
- The independent re-check shares the same reconstructed pair table and the same intended mixed-radix convention; it is an implementation cross-check, not an independent mathematical validation of the YAH paper.
