import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 26 of 52 (50 runs). -/

namespace Collatz.Floor36.Part026

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 68, 12, 76, 28, 92, 124, 34, 98, 18, 50, 114, 6, 70, 22, 86, 118, 14, 78, 46, 110, 30, 94, 62,
  126]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  242, 0, 267, 146, 165, 0, 0, 170, 156, 254, 0, 265, 255, 0, 252, 378, 375, 0, 261, 0, 268, 166,
  0, 167, 251, 245, 0, 0, 265, 269, 249, 256, 0, 0, 361, 385, 0, 150, 161, 244, 0, 237, 256, 0,
  281, 361, 366, 0, 260, 0, 245, 259, 250, 0, 0, 151, 152, 260, 0, 257, 362, 397, 0, 0, 471, 500,
  356, 0, 360, 256, 252, 0, 0, 350, 355]

theorem paths_eq : openPaths subDepth (top 26) = paths := by decide +kernel

theorem paths_len : paths.length = 25 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 26) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 11 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 15 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 23 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 28 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 31 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 35 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 39 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 44 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 46 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 50 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 55 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 59 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 61 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 64 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 65 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 26) :=
  covered_of_runs (top_valid 26) paths_eq (by decide) (by decide)
    (fun i hi => a21 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part026
