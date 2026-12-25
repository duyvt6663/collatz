import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 94 of 530 (24 runs). -/

namespace Collatz.Floor40.Part094

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  9, 73, 41, 121, 37, 101, 21, 85, 53, 13, 77, 109]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 309, 309, 208, 0, 206, 215, 215, 0, 210, 0, 212, 301, 0, 307, 204, 208, 0, 0, 314, 298, 408,
  0, 406, 332, 313, 0, 234, 0, 204, 295, 312, 0, 202, 0, 199]

theorem paths_eq : openPaths subDepth (top 94) = paths := by decide +kernel

theorem paths_len : paths.length = 12 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 94) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 94) :=
  covered_of_runs (top_valid 94) paths_eq (by decide) (by decide)
    (fun i hi => a10 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part094
