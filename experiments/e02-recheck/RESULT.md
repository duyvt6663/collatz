# E02 re-check of the 2026 positive-density Lean packages for Collatz

## Plain-language summary
Two teams claim to have proved, in the Lean proof assistant, that a tiny but fixed fraction of numbers (all large enough ranges 1..N) eventually reach 1 under the Collatz rule, and do so quickly (in about 10 x ln n steps). Because a July 2026 bug let a false Lean "proof" slip past the checkers, a green build is not enough. So we built both packages on a Lean version newer than the bug fix (4.35.0-rc2; the fix is 4.32.2), listed which logical assumptions each proof uses (only the three standard ones), re-checked every proof step with Lean's own re-checker and with a second, independently written checker (nanoda), and read the statements to see whether they say what the authors claim. Both packages passed everything we ran. The honest catch is what the theorems mean: the guaranteed fraction is 1 over 2^(2^(2^163)) for package A and 1 over 2^862127422 for package B. These numbers are so large that for every N anyone could ever write down, the guaranteed count is 0, so neither statement tells us anything about any specific number; the content is only the asymptotic claim that a positive fraction works. This does not prove Collatz; it proves a positive lower density, and our checks support that the Lean proofs are sound, not that the English papers are good.

## Package A (AxiomMath/CollatzPositiveDensity @ c2e1f71)
Exact numbers (all from files in this folder):
- Toolchain: leanprover/lean4:v4.35.0-rc2 (lean-toolchain), Mathlib rev 065356127b (lake-manifest.json). 4.35.0-rc2 is later than the 4.32.2 kernel fix.
- Build: `lake build CollatzPosDens Solution Challenge` succeeded, 4419 jobs, wall 974 s (16m13s by `time`), Mathlib from `lake exe cache get` (8915 files). Source: A-build.log.
- Warnings: only 4 "declaration uses sorry", all in Challenge/Basic.lean (lines 31, 45, 63, 75): one per challenge theorem (not just one sorry; the README/lead brief said "the only sorry is in Challenge", true as to file). Zero sorry in CollatzPosDens/ or Solution/.
- Source grep (native_decide, ofReduceBool, ^axiom, sorry, unsafe, implemented_by, extern, csimp, opaque): no hits in CollatzPosDens/ or Solution/ except two comments containing the word "opaque" (Seed/GoodSeed.lean:81, Recipe/S04BhtLe.lean:46). 148,778 lines in CollatzPosDens/.
- `#print axioms` (AxCheckSol.lean, run with `lake env lean`) on all four Solution theorems: [propext, Classical.choice, Quot.sound] only. On the Challenge copy: also sorryAx, as expected.
- leanchecker (Lean's built-in kernel replay, replaces lean4checker): `lake env leanchecker Solution.Basic` exit 0; `lake env leanchecker --fresh Solution.Basic` (replays every constant incl. Mathlib into a fresh environment) exit 0, 2246 s (A-leanchecker-fresh.log).
- Comparator: the Linux sandbox (bwrap/landrun) is not available on macOS. I ran the built-in `lake comparator --config Comparator/comparator.json --inadvisably-no-sandbox` (UNSANDBOXED: not a security guarantee; acceptable here only because I built the code myself). Output (tasks log, piped through tail): it built Challenge.Basic (4 sorry warnings) and Solution.Basic (4412 jobs), exported the 4 named theorems plus axioms from both, then "Running nanoda kernel on solution" -> "nanoda kernel accepts the solution" (nanoda ran about 85 min, 5.9 GB RAM). It then started "Running Lean default kernel on solution" and I mistakenly killed the parent lake process (PID 54796) at 1h35m, while believing it hung, so the comparator's own final verdict line was never printed. Its default-kernel stage was NOT completed by the comparator. Substitutes: leanchecker --fresh Solution.Basic (full replay incl. Mathlib) exit 0; and a re-run of leanchecker on the same export file (see A-export-leanchecker.log, may be incomplete at time of writing).

Statement audit (plain words), Challenge/Basic.lean:
- collatz n = n/2 if n even else 3n+1 (natural-number division, standard Collatz map). collatzAccel n = (3n+1)/2^v2(3n+1) (Syracuse map). ReachWithin f target n steps := some r <= steps with f^[r] n = target.
- Counting set: {n in range N | ReachWithin collatz 1 n floor(10.46 * Real.log n)}; range N = {0..N-1}, so includes n=0 (never reaches 1) and n=1 (0 steps). First theorem counts all n, not only odd; the joint ones add Odd n and the accelerated clock floor(3.4881 log n). Real.log is the natural log (checked with pp.coercions). In the t-versions `Real.log (n/t)` is real division (pretty-printed as ↑n / ↑t).
- Bound: floor(collatzDensity * N) with collatzDensity = 1/2^(2^(2^163)) as a rational (a number with about 10^(10^48) ... digits in the exponent tower; never evaluated). It matches the README. The Lean statement is only this floor bound for every N; it does NOT separately state a positive lower density (liminf), though that follows trivially from floor(cN) >= cN - 1 once the bound holds for all N.
- Vacuity: floor(N/D) = 0 for every N < D, D = 2^(2^(2^163)), so for any N anyone can write down or compute the statement reads "0 <= count" and is true trivially. All content is in the asymptotic regime N >= D. It is not vacuous as a statement (for N >= D it asserts a real positive count), but nothing about specific numbers follows.
- The log-time deadline floor(10.46 ln n) is non-trivial: it is a genuine bound on steps.

Verdict A: PASS WITH CAVEATS. Reasons: build ok, axioms standard, built-in checker full replay ok, nanoda accepted, default kernel accepted the comparator export (re-run by hand, 1316 s); caveats: comparator ran unsandboxed on macOS and my mistaken kill cut its own final stage (the comparator printed no final "okay" line for A); explicit bound is vacuous for all feasible N; Lean statement is the floor bound only.

## Package B (anotb/collatz-density-local @ aeca071)
- Toolchain: leanprover/lean4:v4.35.0-rc2 (>= 4.32.2 fix), same Mathlib rev as A. Build: `lake exe cache get` 167 s, `lake build Challenge Solution Level.Short.Audit` succeeded, 4867 jobs, 5443 s CPU, wall 18m32s (B-build.log). Only warning of kind sorry: Challenge.lean:39 (the single challenge theorem). Many style linter warnings only.
- B vendors A's 1039 CollatzPosDens files; `python3 -I scripts/check_upstream.py`: "1039 upstream files checked, 0 changed, 0 unlisted". Its own additions are in Level/.
- Source grep (native_decide, ofReduceBool, ^axiom, sorry, unsafe, implemented_by, extern, csimp) over Level/, Solution.lean: no hits; native_decide/ofReduceBool in CollatzPosDens/: no hits.
- `#print axioms CollatzLocal.localized_positive_density` (AxCheckSol.lean): [propext, Classical.choice, Quot.sound]. Also Level/Short/Audit.lean prints axioms for 50 internal lemmas, all within the three (two show only [propext]).
- Comparator (UNSANDBOXED, same caveat as A): `lake comparator --config comparator.json --inadvisably-no-sandbox` output (B-comparator.log): "nanoda kernel accepts the solution", "Lean default kernel accepts the solution", "Your solution is okay!", EXIT 0, 578 s. Config lists definition_names: [] so definitions were not separately compared; the theorem statement was.
- `lake env leanchecker --fresh Solution` (full replay incl. Mathlib): exit 0, 1765 s (B-leanchecker-fresh.log).
- Statement audit: Challenge.lean states, for every N: floor((1/2^862127422 : Q) * N) <= card{n in range N | N < 3n, Odd n, ReachWithin collatz 1 n floor(10.42818 * Real.log n), ReachWithin collatzAccel 1 n floor(3.47606 * Real.log n)}. So odd n in (N/3, N), natural log, Collatz and Syracuse maps copied verbatim from A's Challenge. The README matches (K=5 bound floor(N/2^862127422)). Audit.lean restates it with the maps written out as lambdas and it compiles. floor(N/2^862127422)=0 for all N < 2^862127422 (about 10^(2.6*10^8)), so as for A the explicit statement is empty for any writable N. Positive lower density follows from the floor bound but is not stated separately. Bound is a local one: it is about a window, a stronger shape than A's counting but with a much larger fraction (B's fraction is far larger than A's 1/2^(2^(2^163))). Caveat: B's headline numbers (10.42818, 3.47606) differ from A's (10.46, 3.4881): they are different theorems, B reuses A's machinery plus new Level/ files by the B author. Authorship: B's Level files are by Banthia, flagged in formalization.yaml; I did not review the Level proofs by reading, only machine-checked.
Verdict B: PASS WITH CAVEATS. Same vacuity caveat; unsandboxed comparator.

## Exact numbers (command / file)
- A build 974 s, 4419 jobs: A-build.log. A cache 8915 files: A-cache.log. A fresh leanchecker 2246 s exit 0: A-leanchecker-fresh.log. A comparator nanoda ~85 min: tasks log, see above.
- B build 1112 s, 4867 jobs: B-build.log. B comparator 578 s exit 0: B-comparator.log.
- Disk: 21-43 GB free before each big step (df -h /), always above 12 GB.
- 4.35.0-rc2 vs 4.32.2: lean-toolchain files in A-src and B-src.

## Proposed map items
- Claim A: "Lau/AxiomProver: >= floor(N/2^2^2^163) of n<N reach 1 within floor(10.46 ln n) steps" - status: Lean proof independently re-checked (two kernels), statement matches README; paper's math not reviewed.
- Claim B: "Banthia: K=5, floor(N/2^862127422) odd n in (N/3,N) reach 1 within floor(10.42818 ln n)" - same status.
- Experiment E02 outcome: both packages build and replay clean on a post-fix toolchain; no custom axioms; comparator (unsandboxed) accepts.
- Finding headline: "Both 2026 positive-density Lean proofs survive an independent kernel re-check, but their explicit bounds are empty for every N that can be written down."

## Caveats
- Comparator was run with --inadvisably-no-sandbox (macOS cannot run bwrap/landrun); this skips the protection against a malicious Solution, though we built it ourselves and read no hidden instructions. lean4checker is now the built-in leanchecker, which uses the Lean kernel itself (not independent); nanoda is the independent kernel.
- A's comparator default-kernel stage was cut by my kill; not claimed as passed.
- I did not read the mathematical proofs; the audit covers statements and machine checks only. Whether a human-readable paper's argument matches is unreviewed.
- The statement ReachWithin counts n=0 harmlessly; checked pretty-printed coercions only.
- Package folders: A's .lake deleted (as instructed); B's .lake deleted after the checks.

## Late result
- A: leanchecker --from-export on the comparator's own export of A's solution: EXIT 0 (A-export-leanchecker.log), which covers the default-kernel stage the comparator was cut off at.
