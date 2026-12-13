# Pilot SAT-3: SAT encoding of bounded cycles

I wrote a SAT encoding of the shortcut map for both `3x+1` and `3x+5`:  take a number `n` below `2^b`; if it is even, replace it by `n/2`, and if it is odd, replace it by `(3n+c)/2`, where `c` is 1 or 5.  For fixed exact period `L` and fixed number `K` of odd steps, the encoding asks whether `L` such states can form a cycle with exactly `K` odd states, using a Boolean circuit for the arithmetic plus a cardinality constraint.  I ran the formulas through PySAT's `cd195` solver.  The encoding re-built all six `3x+5` cycles below `2^24` (periods 2, 3, 5, 5, 27, 27) exactly as an independent exhaustive search found them, and it also re-built the `3x+1` cycle `[1,2]`.  In a 556-instance b=24 sweep over all feasible `(L,K)` with `L <= 30`, 263 instances returned UNSAT, 4 returned SAT (five concrete cycles, all among the six known `3x+5` cycles or `[1,2]`), and 289 hit the per-instance timeout; the two long `3x+5` L=27 cycles were then found by a separate longer run.  This is finite bounded computation only; it is not a claim about the Collatz conjecture.

## What was encoded

The map is
`T_c(n) = n/2` if `n` is even, and `(3n+c)/2` if `n` is odd (`c=1` or `c=5`).

For parameters `(c,b,L,K)`, `sat_cycles.py` builds a CNF as follows:

- `L` Boolean vectors `n_i[0..b-1]`, where bit 0 is the parity and the integer is `sum_j n_i[j] 2^j`.
- For each `i`, a Boolean adder circuit computes the odd branch `(3*n_i+c)/2`; a mux selected by `n_i[0]` connects the even branch `n_i >> 1` or the odd branch to `n_{i+1}` (indices modulo `L`).
- The odd branch is computed at `b+2` bits so an unselected odd branch of an even state is not forced to fit in `b` bits; when state `i` is odd, the quotient is required to fit in `b` bits.
- A PySAT sequential-counter cardinality constraint enforces exactly `K` of the `L` low bits (parities) to be true.
- Exact period is enforced by `n_i != n_0` for every `1 <= i < L`, so a shorter cycle is not accepted as a period-`L` cycle.
- A model is independently checked with direct integer arithmetic, parity count, and bounds before being reported.

The b=24, L=27, K=17 formula has 4638 variables and 27099 clauses.  At b=13 the same shape has 2867 variables and 16451 clauses.

Commands and source files:

```bash
python3 -m pip install --user python-sat z3-solver
python3 experiments/pilot-sat-3/sat_cycles.py --c 5 --b 24 --L 27 --K 17 --enumerate --max-cycles 2 --json
```

The installed environment was Python 3.13.17, PySAT 1.9.dev27, and z3-solver 5.5.0 (Z3 was installed but not used).  The solver name in the result files is `cd195`.

## Exact results

### Known-cycle validation at b=24

The exact-period SAT encoder found these cycles.  All formulas below are `c,b,L,K,n_vars,n_clauses,build_s,solve_s,total_s`; the full table is in `experiments/pilot-sat-3/cycles_found.md`.

- `c=1,b=24,L=2,K=1`: vars=298, clauses=1871, build=0.004615 s, solve=0.001889 s, total=0.006503 s, cycle `[1, 2]`.  Source: `experiments/pilot-sat-3/timed_sweep_b24.csv`.
- `c=5,b=24,L=2,K=1`: vars=298, clauses=1871, build=0.097670 s, solve=0.001874 s, total=0.099543 s, cycle `[5, 10]`.  Source: `experiments/pilot-sat-3/timed_sweep_b24.csv`.
- `c=5,b=24,L=3,K=1`: vars=460, clauses=2857, build=0.005800 s, solve=0.002704 s, total=0.008504 s, cycle `[1, 4, 2]`.  Source: `experiments/pilot-sat-3/timed_sweep_b24.csv`.
- `c=5,b=24,L=5,K=3`: vars=790, clauses=4839, build=0.100893 s, solve=0.005403 s, total=0.106296 s, cycles `[19, 31, 49, 76, 38]` and `[23, 37, 58, 29, 46]`.  Source: `experiments/pilot-sat-3/timed_sweep_b24.csv`.
- `c=5,b=24,L=27,K=17`: vars=4638, clauses=27099, build=0.019965 s, solve=15.258993 s, total=15.278958 s, cycles `[187, 283, 427, 643, 967, 1453, 2182, 1091, 1639, 2461, 3694, 1847, 2773, 4162, 2081, 3124, 1562, 781, 1174, 587, 883, 1327, 1993, 2992, 1496, 748, 374]` and `[347, 523, 787, 1183, 1777, 2668, 1334, 667, 1003, 1507, 2263, 3397, 5098, 2549, 3826, 1913, 2872, 1436, 718, 359, 541, 814, 407, 613, 922, 461, 694]`.  Command: `python3 experiments/pilot-sat-3/sat_cycles.py --c 5 --b 24 --L 27 --K 17 --enumerate --max-cycles 2 --json`; source: `experiments/pilot-sat-3/target_c5_b24_L27_K17.json`.

### b=24 sweep over all feasible `(L,K)` with `L <= 30`

Command:

```bash
python3 experiments/pilot-sat-3/run_timed_sweep.py --c 1 5 --b 24 --L-start 1 --L-end 30 --timeout 20 --jobs 24 --out-csv experiments/pilot-sat-3/timed_sweep_b24.csv --out-json experiments/pilot-sat-3/timed_sweep_b24.json > experiments/pilot-sat-3/timed_sweep_b24.log 2>&1
```

The sweep had 556 instances (278 per `c`).  Feasibility used `K >= 1` and `2^L > 3^K`; the latter is necessary for a nonconstant positive cycle.  Each child instance had a 20 s wall-clock limit.

- All 556: 4 SAT, 263 UNSAT, 289 TIMEOUT, 0 ERROR; sweep elapsed 297.334 s.  Source: `experiments/pilot-sat-3/timed_sweep_b24.json`.
- `c=1`: 278 instances: 1 SAT, 133 UNSAT, 144 TIMEOUT.  Completed formulas ranged over 298..4986 variables and 1871..29781 clauses.  Slowest completed instance: `L=16,K=6`, UNSAT, 2658 variables, 15857 clauses, 17.799231 s.  Source: `experiments/pilot-sat-3/summary.json` and `experiments/pilot-sat-3/summary.md`.
- `c=5`: 278 instances: 3 SAT, 130 UNSAT, 145 TIMEOUT.  Completed formulas ranged over 298..4986 variables and 1871..29781 clauses.  Slowest completed instance: `L=27,K=4`, UNSAT, 4482 variables, 26787 clauses, 17.210280 s.  Source: `experiments/pilot-sat-3/summary.json` and `experiments/pilot-sat-3/summary.md`.
- The complete per-L breakdown is in `experiments/pilot-sat-3/summary.md`.  For example, at `L=30` there are 18 feasible `K` for each `c`; in both cases `K=1,2,3,4` returned UNSAT and `K=5..18` hit the 20 s limit.  For `c=1,L=30,K=4`: 4986 variables, 29781 clauses, solve 13.205514 s; for `c=5,L=30,K=4`: 4986 variables, 29781 clauses, solve 12.491722 s.  Source: `experiments/pilot-sat-3/timed_sweep_b24.csv`.

### Independent exhaustive cross-check at b=24

Command (run once for each `c`):

```bash
python3 experiments/pilot-sat-3/exhaustive_check.py --c 1 --b 24 --max-L 16777216 --json > experiments/pilot-sat-3/exhaustive_c1_b24.json
python3 experiments/pilot-sat-3/exhaustive_check.py --c 5 --b 24 --max-L 16777216 --json > experiments/pilot-sat-3/exhaustive_c5_b24.json
```

This walks the finite functional graph on all positive integers below `2^24`, keeping only edges that stay below the bound; it does not use the SAT encoder.

- `c=1`: bound 16,777,216, 1 cycle total, `L=2,K=1`, cycle `[1, 2]`; elapsed 13.080143 s.  Source: `experiments/pilot-sat-3/exhaustive_c1_b24.json`.
- `c=5`: bound 16,777,216, 6 cycles total; parameters `(L,K)` are `(2,1)`, `(3,1)`, `(5,3)` twice, and `(27,17)` twice; elapsed 12.496195 s.  Source: `experiments/pilot-sat-3/exhaustive_c5_b24.json`.
- A direct arithmetic audit re-checked all 7 collected cycles: every consecutive step is correct, every odd count and bound is correct, and all 7 passed.  Command: `python3 experiments/pilot-sat-3/audit_cycles.py`; source: `experiments/pilot-sat-3/cycle_audit.json`.

### Encoder verification against exhaustive search at b=10

Command:

```bash
python3 experiments/pilot-sat-3/verify_encoding.py --max-b-gate 6 --b-e2e 10 --Lmax 30 --out-json experiments/pilot-sat-3/verify_encoding_b10.json
```

This checks the adder gates on all 8 input assignments, checks the odd-quotient arithmetic on 126 cases, and compares SAT results against exhaustive search for every feasible `(L,K)` up to `L=30`.  Source: `experiments/pilot-sat-3/verify_encoding_b10.json`.

- `all_passed: true`.
- Gate truth tables: `xor3_cases=8`, `add3_cases=8`.
- Odd-quotient cases: 126.
- `c=1`: 278 instances checked, 1 expected cycle, 0 mismatches, elapsed 21.008899 s.
- `c=5`: 278 instances checked, 3 instances with expected cycles (4 concrete cycles), 0 mismatches, elapsed 20.985621 s.

### Minimum bit-width scaling

Command:

```bash
python3 experiments/pilot-sat-3/run_scaling.py --max-b 24 --out-csv experiments/pilot-sat-3/scaling.csv --out-json experiments/pilot-sat-3/scaling.json > experiments/pilot-sat-3/scaling.log 2>&1
```

This ran 96 SAT instances over five target shapes, from the smallest width at which the target cycle fits up to `b=24`; all 96 returned SAT.  Source: `experiments/pilot-sat-3/scaling.csv` and `experiments/pilot-sat-3/scaling.json`.

- `c=1,L=2,K=1`: first SAT at `b=2`, 56 variables, 375 clauses, total 0.000609 s; at `b=24`, 298 variables, 1871 clauses, solve 0.000793 s.
- `c=5,L=2,K=1`: first SAT at `b=4`, 78 variables, 511 clauses, total 0.000631 s; at `b=24`, 298 variables, 1871 clauses, solve 0.001193 s.
- `c=5,L=3,K=1`: first SAT at `b=3`, 103 variables, 673 clauses, total 0.001059 s; at `b=24`, 460 variables, 2857 clauses, solve 0.001125 s.
- `c=5,L=5,K=3`: first SAT at `b=7`, 297 variables, 1847 clauses, total 0.001748 s; at `b=24`, 790 variables, 4839 clauses, solve 0.001876 s.
- `c=5,L=27,K=17`: first SAT at `b=13`, 2867 variables, 16451 clauses, total 0.032237 s; at `b=24`, 4638 variables, 27099 clauses, solve 13.181309 s, total 13.197182 s.

## Dead ends

- **A four-input adder with one carry bit was wrong.**  The carry out of a four-input sum can be 2, but the first version stored it in one Boolean.  It made legitimate cycles return UNSAT.  Replacing it with two chained three-input ripple-carry additions fixed the arithmetic.
- **A threshold "at least two of four" encoding was wrong.**  The first pair-clause construction did not encode the intended threshold.  It was replaced with three-input full adders and explicit threshold clauses.
- **Unselected odd branches were forced to fit in `b` bits.**  For an even state, the odd branch is irrelevant, but the first formula still required it not to overflow.  This falsely returned UNSAT for `[1,2]` at `b=2`, `[5,10]` at `b=4`, and `[1,4,2]` at `b=3`.  Fixing it required computing the odd quotient at `b+2` bits and only constraining the upper bits when the state is odd.
- **A thread timer on the solver did not reliably stop one long call.**  `solve_limited(expect_interrupt=True)` plus a timer interrupt was tried and did not return within an external 30 s limit.  The timed sweep therefore runs each instance in a killable subprocess and labels a killed run `TIMEOUT`, never UNSAT.
- **The 20 s concurrent sweep leaves many hard instances without a final SAT/UNSAT answer.**  289 of 556 instances are TIMEOUT, including all `L=30` instances with `K >= 5` for both `c`.  These are not negative results.  In fact `c=5,L=27,K=17` timed out in the concurrent sweep but a standalone run finished in 15.278958 s and found both cycles.
- **Longer standalone attempts for two hard instances did not finish.**  A 150 s attempt at `c=1,b=24,L=27,K=17` and a 150 s attempt at `c=5,b=24,L=30,K=18` both produced no JSON and were killed.  Notes: `experiments/pilot-sat-3/target_c1_b24_L27_K17.timeout.txt` and `experiments/pilot-sat-3/target_c5_b24_L30_K18.timeout.txt`.  These are TIMEOUTs, not UNSAT.
- **Enumerating with the default `max_cycles=100` wasted time after both L=27 cycles were found.**  The run was still active after about two minutes, so it was stopped.  Rerunning with `--max-cycles 2` completed in 15.278958 s and returned the two cycles.  The extra work was the attempt to keep searching for additional models.
- **The b=16 end-to-end cross-check was started but not completed** within the session budget; no b=16 result is used here.  The completed end-to-end check uses `b=10`.
- **Earlier partial all-K sweeps were discarded.**  They were made before the arithmetic fixes above, so they are not cited as final results.

## Caveats

- These are finite computational results about numbers below `2^24` and exact shortcut periods up to `L=30` (plus the separately run L=27 target).  They say nothing about unbounded Collatz trajectories or about cycles with larger elements or longer periods.
- "Period `L`" here means the number of steps of the shortcut map `T_c`, not the number of steps of the standard `3x+1` map.
- UNSAT means only that the SAT solver returned UNSAT for that particular bounded formula.  A TIMEOUT is not evidence of absence.
- The sweep's 20 s timeout was applied under 24 concurrent child processes, so its timeout status is a wall-clock statement under load, not a measured lower bound on each instance's standalone solve time.
- The arithmetic circuit was checked exhaustively at small bit widths and end-to-end against exhaustive search at `b=10`; this greatly reduces but does not rigorously establish an encoding error at larger `b` or `L`.
- The independent exhaustive search at `b=24` covers all positive states below `2^24`; no source outside this checkout was used, and no claim is made that these are all cycles of the unbounded maps.
