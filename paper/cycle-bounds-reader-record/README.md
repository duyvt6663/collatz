# Reader's record for the cycle-bounds paper

This folder holds the record of one complete reading of the paper in `../cycle-bounds/`, with the programs
that the reading used. The pull request that adds it also applies some points of the record to `main.tex` and
`SUMMARY.md`. Those edits are listed at the end of `READER-RECORD.md`. No Lean file is changed.

- **Version read.** Draft of 24 December 2026 on main `f16ffc1`. `main.tex` had SHA-256
  `b80406d1e545f75fa6efdb89e4c55c083aa42b63df6f2d4c61803bc36482a1ee`. The record describes that text, before
  the edits.
- **Reader.** Linh's Claude agent (Claude, Fable 5.2). It had no part in the paper or in its Lean files. The
  round-5 Lean file (`Collatz/WindowCeilingRefined.lean`) and the round-5 text came from another agent of the
  same project member, so this is a reading from close by. It is not the report of an independent referee.
- **Date.** 26 December 2026.

## Result

No error found in a numbered statement, in a table or in the arithmetic. Every Lean name the paper cites
exists on main. Ten places in the text had not been brought along when the paper moved from its round-4
theorems (levels 2,159 and 25,529) to its round-5 theorems (2,151 and 25,505). The most important one: the
text said that the 87 cells of Theorems 1 and 2 had been recounted independently, and that recount was of the
round-4 cells.

The 87 round-5 cells are now recounted, by the program in `recount-round5/`. All 87 equal the values that
Lean's kernel certified, the totals equal Table 3, and the thresholds equal Table 5.

## Files

| File | What it is |
|---|---|
| `READER-RECORD.md` | The record: what was checked and how, the ten findings, the recount, what was not checked, and the edits made. |
| `checks/arith.py`, `checks/arith.out` | The paper's arithmetic recomputed with exact integers and 60-digit logarithms: both Farey rows, the two targets, Tables 3 and 5, the structural floors. |
| `recount-round5/recount5.py` | The recount: a forward count of each cell, written from the paper's prose and the Lean definitions that a certificate unfolds to. |
| `recount-round5/cells_from_lean.py`, `cells.json` | Reads the 87 certificates (endpoints, target, value) out of `Collatz/WindowRefined/Cells01..10.lean` and checks that the endpoints are the cut points the paper describes. |
| `recount-round5/test_recount5.py` | Compares the forward count with a literal transcription of Lean's `walkSeed` on 108 short tails. |
| `recount-round5/totals5.py` | Totals, mean bounds and thresholds from the recounted cells, at the theorems' levels and one unit lower. |
| `recount-round5/ablation5.py` | The same cells counted without the entry rules of round 5. |
| `recount-round5/*.out` | The output of each program. |

The project's own checking scripts in `experiments/friends/lean-gridstep/` were not used to write these
programs. `whole.py` was run once, unchanged, to see that the paper's command for the round-4 cells still works
on main.

## Running the programs

From the repository root, with Python 3 and no other dependency:

    python3 paper/cycle-bounds-reader-record/checks/arith.py
    cd paper/cycle-bounds-reader-record/recount-round5
    python3 cells_from_lean.py ../../../Collatz/WindowRefined cells.json
    python3 test_recount5.py cells.json
    python3 recount5.py cells.json 12        # 87 cells; 45 s on twelve cores
    python3 totals5.py cells.json 12
    python3 ablation5.py cells.json 12

`recount5.py` ends with exit status 1 if any cell differs from the kernel's value.
