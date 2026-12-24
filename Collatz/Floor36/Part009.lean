import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 9 of 52 (50 runs). -/

namespace Collatz.Floor36.Part009

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 8, 72, 24, 88, 120, 2, 66, 18, 82, 114, 10, 74, 42, 106, 26, 90, 58, 122, 14, 46, 110, 30,
  94]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  245, 262, 0, 0, 164, 162, 151, 0, 156, 268, 255, 0, 244, 248, 0, 0, 353, 367, 281, 249, 0, 154,
  0, 153, 260, 252, 0, 239, 246, 0, 0, 348, 363, 238, 232, 0, 0, 273, 249, 150, 0, 151, 247, 237,
  0, 0, 372, 371, 470, 0, 476, 365, 368, 0, 0, 251, 235, 342, 0, 363, 285, 0, 249, 0, 251, 256,
  393, 0, 351, 162, 150, 0, 0, 262, 244]

theorem paths_eq : openPaths subDepth (top 9) = paths := by decide +kernel

theorem paths_len : paths.length = 25 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 9) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 16 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 23 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 27 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 31 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 33 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 38 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 43 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 47 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 48 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 9) :=
  covered_of_runs (top_valid 9) paths_eq (by decide) (by decide)
    (fun i hi => a21 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part009
