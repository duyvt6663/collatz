import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 40 of 52 (60 runs). -/

namespace Collatz.Floor36.Part040

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  20, 84, 76, 44, 108, 28, 92, 53, 117, 13, 77, 45, 61, 125, 67, 35, 99, 19, 83, 7, 71, 39, 15, 79,
  47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  164, 168, 0, 0, 238, 247, 237, 0, 247, 358, 339, 0, 0, 238, 239, 255, 0, 237, 154, 156, 0, 264,
  277, 0, 0, 146, 172, 366, 0, 352, 252, 244, 0, 0, 255, 240, 159, 0, 158, 238, 249, 0, 254, 0,
  266, 347, 351, 0, 0, 259, 236, 243, 0, 254, 157, 147, 0, 343, 0, 428, 237, 255, 0, 0, 235, 268,
  0, 355, 355, 455, 0, 474, 351, 350, 0, 0, 270, 267, 352, 0, 341, 249, 253, 0, 0, 261, 247, 154,
  0, 150]

theorem paths_eq : openPaths subDepth (top 40) = paths := by decide +kernel

theorem paths_len : paths.length = 30 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 40) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 26 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 29 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 45 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 49 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 53 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 57 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 60 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 65 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 68 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 69 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 72 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 86 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 40) :=
  covered_of_runs (top_valid 40) paths_eq (by decide) (by decide)
    (fun i hi => a25 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part040
