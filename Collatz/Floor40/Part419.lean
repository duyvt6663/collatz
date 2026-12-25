import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 419 of 530 (88 runs). -/

namespace Collatz.Floor40.Part419

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  104, 24, 56, 120, 4, 68, 36, 20, 84, 92, 60, 124, 9, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101,
  21, 85, 117, 13, 77, 45, 109, 29, 93, 61, 125, 7, 71, 103, 23, 87, 55, 119, 15, 47, 111]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  202, 0, 198, 222, 218, 0, 218, 0, 197, 305, 317, 0, 0, 325, 301, 400, 0, 403, 316, 306, 0, 314,
  0, 312, 237, 216, 0, 206, 0, 215, 299, 315, 0, 0, 209, 201, 211, 217, 0, 209, 0, 206, 318, 328,
  0, 0, 411, 413, 303, 0, 326, 200, 208, 0, 0, 324, 305, 428, 0, 406, 325, 297, 0, 0, 222, 197,
  313, 0, 319, 209, 215, 0, 0, 307, 309, 207, 224, 0, 0, 293, 300, 425, 0, 415, 320, 302, 0, 0,
  205, 212, 413, 0, 411, 515, 504, 0, 0, 310, 308, 413, 0, 442, 0, 232, 214, 312, 0, 304, 0, 215,
  249, 216, 0, 232, 312, 308, 0, 0, 316, 305, 411, 0, 415, 204, 203, 0, 197, 0, 202, 318, 314, 0]

theorem paths_eq : openPaths subDepth (top 419) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 419) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 61 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 69 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 74 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 83 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 85 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 90 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 92 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 93 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 124 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 129 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 419) :=
  covered_of_runs (top_valid 419) paths_eq (by decide) (by decide)
    (fun i hi => a41 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part419
