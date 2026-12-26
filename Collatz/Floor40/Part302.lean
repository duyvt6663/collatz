import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 302 of 530 (24 runs). -/

namespace Collatz.Floor40.Part302

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 66, 98, 50, 6, 70, 38, 14, 78, 110, 30, 94]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  211, 206, 0, 0, 308, 297, 205, 199, 0, 210, 213, 0, 0, 297, 318, 209, 0, 213, 207, 207, 0, 412,
  406, 0, 0, 324, 301, 312, 312, 0, 0, 207, 225, 309, 0, 311]

theorem paths_eq : openPaths subDepth (top 302) = paths := by decide +kernel

theorem paths_len : paths.length = 12 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 302) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 302) :=
  covered_of_runs (top_valid 302) paths_eq (by decide) (by decide)
    (fun i hi => a10 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part302
