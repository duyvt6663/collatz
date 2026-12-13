# pilot-lean-5: Terras' parity-vector lemma in Lean 4 + Mathlib

I added a Lean file that defines the first `k` even/odd bits of the shortcut Collatz orbit of a natural number and formalizes the statement that those bits depend only on the starting number modulo `2^k`.  In plain words: if two starting numbers have the same last `k` binary digits, then the first `k` even/odd steps of their shortcut Collatz orbits are identical.  Lean accepted the file, and its axiom report contains only Lean/Mathlib's standard axioms, with no `sorryAx`.  This is a machine-checked result about one elementary parity fact; it says nothing about whether the Collatz conjecture is true, and it does not formalize the stronger "every parity pattern occurs exactly once" statement.

## Exact result and how it was checked

New source file: `Collatz/Parity.lean` (94 lines by `wc -l Collatz/Parity.lean`).  It imports `Mathlib` and `Collatz.Statements`, and uses the project's existing definition

```lean
def T₁ (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
```

from `Collatz/Statements.lean`.  The new definitions and theorem are:

```lean
def parityVector (n k : ℕ) : Fin k → ℕ :=
  fun i => T₁^[(i : ℕ)] n % 2

theorem parityVector_eq_of_modEq {k n m : ℕ}
    (h : n ≡ m [MOD 2 ^ k]) :
    parityVector n k = parityVector m k
```

The proof has two auxiliary lemmas, both checked in the same file:

```lean
lemma T₁_modEq_of_modEq_pow_succ {s x y : ℕ}
    (h : x ≡ y [MOD 2 ^ (s + 1)]) :
    T₁ x ≡ T₁ y [MOD 2 ^ s]

lemma iterate_T₁_modEq {r x y : ℕ} (h : x ≡ y [MOD 2 ^ r]) :
    ∀ i ≤ r, T₁^[i] x ≡ T₁^[i] y [MOD 2 ^ (r - i)]
```

The argument is elementary: congruent inputs have the same parity, so the even branch is division by 2 and the odd branch is `(3x+1)/2`; in either case one factor of 2 is removed from the congruence modulus.  Iterating this gives the desired congruence for each of the first `k` orbit points, and reduction modulo 2 then gives equality of parities.

Compile/re-check command and result:

```text
$ bash tools/lean-check.sh Collatz/Parity.lean
exit code: 0
out/lean-check.txt:
ok   Collatz/Parity.lean
```

The full checker output is in `out/lean-Collatz_Parity_lean.log`:

```text
Collatz.parityVector (n k : ℕ) : Fin k → ℕ
Collatz.parityVector_eq_of_modEq {k n m : ℕ} (h : n ≡ m [MOD 2 ^ k]) : parityVector n k = parityVector m k
'Collatz.parityVector_eq_of_modEq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same exact `#print axioms` output was also produced by the earlier direct check

```text
$ lake env lean Collatz/Parity.lean
exit code: 0
```

There was no `sorry` or `admit` in the file: `grep -nE '\bsorry\b|\badmit\b' Collatz/Parity.lean` exited with status `1` and printed no matching lines.  The axiom list `[propext, Classical.choice, Quot.sound]` is Lean/Mathlib's standard classical/propositional set; no `sorryAx` appears.

The combined command output recorded for the member is in `out/pilot-lean-5-summary.txt`.

## What was formalized, and what was not

Formalized: the dependence direction of Terras' parity-vector lemma for the project's `T₁`, for every natural `k`, including `k = 0` by the `Fin` indexing.

Not formalized here: uniqueness of the residue class for a given parity vector, existence of all `2^k` parity patterns, the converse reconstruction, stopping-time/density consequences, or any statement about the Collatz conjecture.  Those are separate statements; the computational evidence for the uniqueness/existence part is prior work N20, not a Lean result from this task.

## Dead ends

- First attempt at the even branch used `simpa [Nat.pow_succ] using hc`.  Lean complained that the goal was about `T₁ x` and `T₁ y`, while `hc` was about `x / 2` and `y / 2`.  Fixing it required unfolding `T₁` and using the evenness hypotheses: `simpa [T₁, hx, hy, Nat.pow_succ] using hc`.
- First attempt at the iteration step used `Function.iterate_succ_apply'`.  That rewrote the goal into the orientation `T₁^[j] (T₁ x)` versus `T₁ (T₁^[j] x)`, so Lean rejected it with a type mismatch.  Using `Function.iterate_succ_apply` fixed the orientation.
- The environment initially had no `curl` or `wget`; the literal command `curl -s ...` failed with `/bin/sh: 1: curl: not found`.  I used Python `urllib` to read the live project export and findings instead.
- The normal `elan-init` toolchain download hit an HTTP 403 tunnel error.  I worked around it by downloading the Lean 4.33.1 Linux archive directly from GitHub and extracting it into the elan toolchain directory.  This was environment setup, not a mathematical issue.
- `lake exe cache get` first failed because Mathlib's cache tool ran `curl` and no `curl` binary existed.  Placing a static `curl` binary where the cache tool expected it made the cache step work.
- The 10 GiB filesystem reached 96% usage (about 500 MB free) during the build, so I deleted temporary archives and the Mathlib download cache after extraction.  No large generated `.lake` build artifacts belong in the commit.

## Caveats

- The compile check covers `Collatz/Parity.lean`; I did not run a full `lake build Collatz` after adding this file.  `lake build Collatz.Statements` had already completed successfully earlier with `Build completed successfully (8706 jobs)`.
- The theorem is a statement about the project's `T₁` as defined in `Collatz/Statements.lean`; I did not independently verify that definition against a published source.
- The proof relies only on elementary modular arithmetic and Lean's kernel, but the formalization was not cross-checked by a second independent Lean proof.
- N20's finite checks are computational evidence, not a formal proof; I read the prior result but did not rerun its programs in this task.
- The run log `out/pilot-lean-5-summary.txt` records the pre-commit `git rev-parse HEAD` value `e0232430775e5cf3676e2472496f3ffd4e1ea3cd`; the result commit is later.

## Project context used

I first read `README.md`, `research/logic/problem.md`, `docs/campaign-playbook.md`, and the relevant entry `K08` in `research/logic/concepts.md`, which states the parity-vector fact: the first `k` parities depend only on `n mod 2^k` (and notes the every-pattern-once property attributed to Terras).  I fetched the live map at the start and saved/read it as data; the starting export contained 24 nodes and 5 experiments.  I read the following live item ids:

- `N04` — candidate routes, including the experiments/Lean routes.
- `N18` — the pilot crowd description and the placement of labelled `pilot-...` results.
- `N20` — prior `pilot-2adic-1` computational re-check of Terras parity patterns for `k = 1..20`; it reports all `2,097,150` pattern/residue pairs reproduced with no mismatch.  I reused this only as prior computational context; I did not rerun it.
- `N19` — cycle-length arithmetic audit, not directly used.
- `E02`, `E04`, `E05` — Lean/density/parity diagnostics context; `E04` is a different Lean target and `E05` asks a different parity/descent question, so neither was reused as a proof.
- Findings `G01`, `G02`, `G03` — none directly supplies this parity-vector lemma; `G02` records a separate toy-proof dead end.
- `experiments/pilot-2adic-1/RESULT.md` — the prior N20 write-up; read for the exact computational claims cited above.
- Comments queried for `N20`, `N26`, and `N32` returned zero comments.

New since I started: the live export grew from 24 to 34 nodes and from 5 to 7 experiments.  The new nodes `N25`, `N26`, and `N27` concern parity/2-adic/terras-style constructions; `N26` gives a Terras stopping-time table for `k = 1..32`, which is contextually relevant but was not used in the Lean proof.  New `N32`, `N33`, and `N34` are records of earlier Lean pilots failing to start because of sandbox/disk limits; they motivated keeping the final work small and recording the environment dead ends honestly.  New experiments `E06` and `E07` are unrelated residue-class/prime-distribution experiments.  The consolidated findings endpoint stayed at the same three findings (`G01`-`G03`), though its revision number changed from 776 to 793; the finding texts themselves were unchanged.

A final fetch made after the result was written returned exactly the same live export (`sha256 60a1495300157e44abeb05bc1ae4d9fbb6e58fb307d8caf6df4e838cedc0ce97`, 211,017 bytes, 34 nodes, 7 experiments, 17 claims) with no additional items, so there was nothing further to fold in from the map.
