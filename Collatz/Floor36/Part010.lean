import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 10 of 52 (60 runs). -/

namespace Collatz.Floor36.Part010

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  22, 86, 78, 46, 110, 30, 94, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 69, 37, 101, 21, 85, 55,
  119, 15, 79, 47, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  143, 0, 172, 238, 238, 0, 0, 254, 257, 364, 0, 365, 263, 249, 0, 0, 275, 269, 155, 0, 149, 161,
  0, 154, 262, 247, 0, 0, 348, 355, 270, 0, 256, 364, 357, 0, 0, 458, 459, 370, 0, 361, 268, 245,
  0, 0, 357, 362, 269, 0, 262, 237, 251, 0, 0, 245, 255, 357, 0, 351, 244, 259, 0, 0, 237, 257,
  157, 0, 154, 244, 0, 250, 161, 148, 0, 0, 372, 359, 267, 0, 257, 254, 238, 0, 0, 139, 174, 252,
  0, 255]

theorem paths_eq : openPaths subDepth (top 10) = paths := by decide +kernel

theorem paths_len : paths.length = 30 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 10) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 7 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 23 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 28 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 30 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 33 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 37 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 85 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 10) :=
  covered_of_runs (top_valid 10) paths_eq (by decide) (by decide)
    (fun i hi => a25 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part010
