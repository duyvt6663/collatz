import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 46 of 52 (50 runs). -/

namespace Collatz.Floor36.Part046

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 65, 33, 97, 17, 81, 49, 113, 41, 105, 25, 57, 121, 5, 69, 21, 85, 53, 39, 103, 47, 111, 31,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  363, 0, 359, 481, 450, 0, 0, 358, 356, 250, 0, 250, 352, 352, 0, 0, 261, 245, 267, 0, 235, 141,
  161, 0, 146, 139, 0, 0, 260, 241, 258, 0, 270, 0, 242, 250, 373, 0, 382, 241, 256, 0, 0, 164,
  137, 0, 354, 367, 257, 0, 252, 241, 251, 0, 0, 261, 269, 149, 0, 172, 151, 168, 0, 0, 258, 263,
  253, 0, 271, 0, 250, 253, 365, 0, 360]

theorem paths_eq : openPaths subDepth (top 46) = paths := by decide +kernel

theorem paths_len : paths.length = 25 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 46) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 9 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 12 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 20 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 64 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 68 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 72 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 75 := forall_lt_chunk a19 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 46) :=
  covered_of_runs (top_valid 46) paths_eq (by decide) (by decide)
    (fun i hi => a20 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part046
