import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 16 of 52 (60 runs). -/

namespace Collatz.Floor36.Part016

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  50, 114, 10, 74, 106, 58, 122, 1, 65, 97, 49, 113, 69, 37, 101, 13, 77, 45, 109, 29, 93, 61, 125,
  19, 83, 75, 43, 107, 27, 91]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  141, 162, 0, 0, 238, 250, 256, 0, 255, 351, 368, 0, 264, 0, 243, 241, 0, 244, 158, 152, 0, 241,
  0, 265, 368, 378, 0, 245, 0, 265, 252, 0, 263, 156, 149, 0, 0, 244, 251, 390, 0, 356, 261, 259,
  0, 252, 0, 244, 353, 372, 0, 0, 374, 354, 443, 0, 481, 154, 163, 0, 0, 251, 240, 375, 0, 351,
  265, 237, 0, 158, 0, 161, 244, 258, 0, 0, 252, 259, 354, 0, 349, 253, 249, 0, 0, 245, 240, 154,
  0, 144]

theorem paths_eq : openPaths subDepth (top 16) = paths := by decide +kernel

theorem paths_len : paths.length = 30 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 16) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 6 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 23 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 25 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 29 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 33 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 39 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 42 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 47 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 49 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 53 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 56 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 61 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 63 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 66 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 71 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 76 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 78 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 81 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 86 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 90 := forall_lt_chunk a22 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 16) :=
  covered_of_runs (top_valid 16) paths_eq (by decide) (by decide)
    (fun i hi => a23 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part016
