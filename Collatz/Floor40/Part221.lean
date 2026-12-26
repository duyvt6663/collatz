import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 221 of 530 (72 runs). -/

namespace Collatz.Floor40.Part221

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  5, 37, 101, 13, 77, 45, 109, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 107, 27, 91,
  59, 123, 7, 71, 39, 119, 15, 79, 47, 111, 31, 95, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  222, 0, 198, 0, 193, 209, 298, 0, 313, 0, 200, 217, 311, 0, 315, 329, 332, 0, 0, 420, 410, 230,
  213, 0, 0, 293, 305, 211, 0, 243, 317, 346, 0, 0, 410, 413, 323, 0, 322, 204, 198, 0, 0, 443,
  412, 491, 0, 506, 308, 310, 0, 0, 424, 419, 219, 0, 216, 297, 314, 0, 220, 0, 195, 206, 218, 0,
  0, 309, 307, 291, 0, 313, 430, 409, 0, 0, 318, 305, 202, 0, 213, 210, 224, 0, 207, 0, 232, 415,
  432, 0, 0, 298, 309, 209, 0, 235, 312, 297, 0, 0, 223, 217, 319, 0, 308, 0, 219, 219]

theorem paths_eq : openPaths subDepth (top 221) = paths := by decide +kernel

theorem paths_len : paths.length = 36 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 221) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 44 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 45 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 47 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 48 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 58 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 86 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 88 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 221) :=
  covered_of_runs (top_valid 221) paths_eq (by decide) (by decide)
    (fun i hi => a34 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part221
