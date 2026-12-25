import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 15 of 52 (50 runs). -/

namespace Collatz.Floor36.Part015

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  36, 100, 20, 52, 116, 28, 92, 10, 74, 42, 58, 122, 6, 70, 38, 102, 22, 86, 54, 118, 14, 46, 110,
  30, 94]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  146, 151, 0, 0, 243, 250, 253, 0, 257, 0, 257, 254, 357, 0, 347, 0, 264, 262, 161, 0, 145, 0,
  405, 359, 248, 0, 241, 246, 268, 0, 0, 158, 161, 249, 0, 263, 342, 356, 0, 0, 247, 246, 266, 0,
  247, 150, 182, 0, 0, 356, 352, 253, 0, 259, 477, 481, 0, 0, 378, 355, 265, 0, 248, 0, 246, 270,
  361, 0, 356, 151, 160, 0, 0, 245, 248]

theorem paths_eq : openPaths subDepth (top 15) = paths := by decide +kernel

theorem paths_len : paths.length = 25 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 15) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 6 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 11 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 33 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 49 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 51 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 15) :=
  covered_of_runs (top_valid 15) paths_eq (by decide) (by decide)
    (fun i hi => a21 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part015
