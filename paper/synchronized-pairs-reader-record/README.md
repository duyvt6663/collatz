# Reader's record for "Synchronized pairs in the Collatz map"

This folder holds the record of one complete reading of the paper in `../synchronized-pairs/`, with the programs
that the reading used. It changes nothing in the paper, its programs or its tests.

- **Version read.** Version 1.0, review candidate 3, 23 December 2026. `main.tex` has SHA-256
  `58c50cde209f17eec2d372ffa9f093efac4fc958a7c42237eb9bea63acaf0fd7`.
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

The paper's own programs were not read and not run. The two sets of programs are independent of each other.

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
