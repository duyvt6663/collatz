import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 7 of 52 (60 runs). -/

namespace Collatz.Floor36.Part007

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 96, 16, 48, 112, 24, 88, 1, 65, 17, 81, 113, 57, 121, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75,
  107, 7, 39, 103, 23, 87]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  154, 0, 164, 241, 274, 0, 0, 260, 262, 259, 246, 0, 0, 357, 370, 247, 244, 0, 0, 152, 153, 0,
  155, 169, 283, 0, 259, 270, 0, 253, 381, 370, 0, 246, 0, 274, 162, 162, 0, 0, 250, 244, 251, 245,
  0, 0, 163, 150, 270, 0, 255, 372, 368, 0, 0, 494, 461, 373, 0, 344, 256, 270, 0, 0, 359, 366,
  239, 0, 252, 376, 355, 0, 259, 0, 246, 0, 255, 250, 252, 241, 0, 0, 403, 384, 154, 0, 153, 253,
  245, 0]

theorem paths_eq : openPaths subDepth (top 7) = paths := by decide +kernel

theorem paths_len : paths.length = 30 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 7) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 26 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 30 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 33 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 37 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 42 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 47 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 51 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 55 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 56 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 57 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 64 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 72 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 82 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 84 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 88 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 7) :=
  covered_of_runs (top_valid 7) paths_eq (by decide) (by decide)
    (fun i hi => a25 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part007
