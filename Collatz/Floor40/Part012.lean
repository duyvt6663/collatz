import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 12 of 530 (24 runs). -/

namespace Collatz.Floor40.Part012

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 80, 48, 40, 104, 24, 88, 120, 12, 76, 108, 60]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  331, 320, 0, 0, 207, 211, 211, 0, 209, 217, 215, 0, 0, 326, 302, 456, 0, 402, 328, 315, 0, 323,
  0, 327, 211, 0, 207, 317, 319, 0, 209, 0, 228, 216, 0, 209]

theorem paths_eq : openPaths subDepth (top 12) = paths := by decide +kernel

theorem paths_len : paths.length = 12 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 12) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 12) :=
  covered_of_runs (top_valid 12) paths_eq (by decide) (by decide)
    (fun i hi => a11 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part012
