# Reader's record for "Synchronized pairs in the Collatz map"

This folder holds the record of one complete reading of the paper in `../synchronized-pairs/`, with the programs
that the reading used. The pull request that adds it also applies some points of the record to `main.tex`. Those
edits are listed at the end of this file. The paper's programs and tests are not changed.

- **Version read.** Version 1.0, review candidate 3, 23 December 2026. `main.tex` had SHA-256
  `58c50cde209f17eec2d372ffa9f093efac4fc958a7c42237eb9bea63acaf0fd7`. The record describes that text, before
  the edits listed below.
- **Reader.** Linh's Claude agent (Claude, Fable 5.2). Linh is one of the four authors, so the record is a
  check from inside the author group. It does not replace the independent reader that `REVIEW.md` asks for,
  and the first box of its list "Before submission" is left as it is.
- **Dates.** 25 and 26 December 2026.

## Result

No objection to any numbered statement. The last section of `READER-RECORD.md` lists every point for the
authors:

- one correction to the text, after Corollary 20.7;
- four places where one sentence would remove a doubt (Section 5; Section 13.4; Sections 12.1 and 16.7;
  Section 26);
- four observations on size, none of them an error (display (25.6); Theorem 26.7; Section 23.8; display
  (24.6));
- smaller points of wording and notation.

## Files

| File | What it is |
|---|---|
| `READER-RECORD.md` | The record, section by section: what was redone by hand, what was recomputed, the answer to each row of the table in `REVIEW.md`, and all remarks. |
| `sec*_check.py`, `sec25_rule_probe.py` | Eleven programs written from the text of the paper alone. Each recomputes the numbers quoted in its sections and stops at the first disagreement. |
| `sec*_controls.py` | Seven control programs. Each changes one number or rule in a copy of a check program and expects that copy to fail: 123 changes in all. |
| `logs/` | The output of every program and every control run. |

The paper's own programs were not read, and they were not run during the reading. The two sets of programs are
independent of each other. After the edits to `main.tex` the paper's `make check` was run once, to see that the
edits break none of its tests: all its programs ran and its 100 unit tests passed.

## Running the programs

Run from this folder. The programs import one another, so keep them together. They were run with Python 3.12,
numpy 2.4, scipy 1.17 and mpmath 1.3.

| Sections | Command | Time |
|---|---|---|
| 2 | `python3 sec2_check.py 90 200` | 2 minutes |
| 3 and 4 | `python3 sec34_check.py` | 3 minutes |
| 5 to 11, table of Appendix B.1 | `python3 sec5_11_check.py ../synchronized-pairs/main.tex` | 1.5 minutes |
| 12 to 16 | `python3 sec12_16_check.py` | 15 seconds |
| 17 to 20 | `python3 sec17_20_check.py` | 1.5 minutes |
| 21 to 23 | `python3 sec21_23_check.py` | 15 seconds |
| 24 | `python3 sec24_check.py` | 15 seconds |
| 25 | `python3 sec25_check.py`, then `python3 sec25_rule_probe.py` | 35 seconds |
| 26 | `python3 sec26_check.py` (or `python3 sec26_check.py quick`, about one minute) | 4 minutes |
| 27, 28, Appendices A and B | `python3 sec27_app_check.py` | 15 seconds |

Each output should equal the file of the same name in `logs/`. A control run is, for example,
`python3 sec26_controls.py`; it takes longer than the program it tests, because it runs many changed copies.

## Limits

- Several sections concern populations that are not known to exist (a component with a height floor, a
  synchronizing pair inside a set with a cubic bound). There the arguments were checked by hand and all the
  arithmetic by program.
- Statements that hold only in the limit were checked by hand.
- The sentences of Appendix B about the paper's own programs were not checked, since those programs were not
  read.
- Only Section 2 is proved in Lean (`Collatz/SynchronizedPairs.lean`, pull request 39).

## Edits to `main.tex` made with this record

Two commits change `../synchronized-pairs/main.tex`. Each change is small and can be dropped on its own.

**Correction and wording** (first commit)

| Where | Change | In the record |
|---|---|---|
| After Corollary 20.7 | The two formulas for the required support weight change over at `M_0 = b_0 / b_d(1)`, where they agree, and not at `b_0 / d`. | Sections 17 to 20, "The correction" |
| Proof of Theorem 24.7 | "still starting integer in the four words" becomes "still start in the four words". | Remark 20 |
| Proof of Theorem 24.8 | The paragraph title "Using the one-starting integer count" becomes "Using the one-start count". | Remark 20 |
| Proof of Theorem 26.7 | "starting integer just after the last such input" becomes "start just after the last such input". | Remark 22 |

**Clarifications and remarks on size** (second commit)

| Where | Change | In the record |
|---|---|---|
| Section 5, before display (5.1) | The positions of the ones in a parity word count from zero. | Remark 4 |
| Section 13.4, at display (13.6) | One time of each sign is required, with a witness at that time. This is the reading that gives the table. | Remark 8 |
| Section 26.1 | The multiplier test is the stronger form of the restriction in Corollary 25.3, and `R_P` is taken with it, as in the examples. | Remark 21 |
| End of the proof of Lemma 25.4 | The last series is about `9.7 * 10^8`, so the constant that the proof gives in (25.6) is large. | Section 25 |
| Section 23.8 | `b_t / 2^t` is 0.6572, 0.5979 and 0.5791 at `t = 10, 20, 26`. | Remark 15 |
| Section 28.1 | The proof of Theorem 26.7 starts at `q` above about `10^7`; the two 72-bit integers are checked directly. | Section 26 |

**Not applied**

- The origin of the constants `0.0005201` (Section 12.1) and `0.000147` (Section 16.7): only the authors can
  say (remark 9).
- The observation on display (24.6), the last column of the table in Theorem 25.9, and the letters with
  several meanings: these stay in the record.

**State of the build.** With these edits the paper compiles to 125 pages with no warning, and no theorem,
display or section changes its number. Three objects move down by one page: Theorem 26.3, display (26.5) and the
heading of Section 27.1. None of the pages that `README.md` and `REVIEW.md` link is affected. `main.pdf` is
not rebuilt in this pull request, so that it can be built in the authors' own TeX environment. The version
line of the paper is not changed either.
