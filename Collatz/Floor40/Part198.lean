import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 198 of 530 (96 runs). -/

namespace Collatz.Floor40.Part198

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  98, 18, 50, 114, 86, 54, 118, 14, 78, 30, 62, 126, 1, 65, 97, 17, 81, 49, 113, 9, 41, 105, 3, 35,
  99, 19, 83, 51, 115, 11, 75, 43, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  205, 0, 204, 215, 236, 0, 218, 0, 200, 311, 301, 0, 209, 0, 219, 295, 305, 0, 0, 201, 202, 293,
  0, 334, 207, 203, 0, 298, 305, 0, 422, 0, 428, 303, 306, 0, 0, 205, 206, 294, 0, 329, 0, 216,
  211, 205, 0, 212, 306, 309, 0, 0, 303, 300, 420, 0, 425, 202, 211, 0, 209, 0, 200, 311, 306, 0,
  195, 199, 0, 213, 0, 205, 296, 296, 0, 0, 416, 415, 302, 0, 318, 206, 203, 0, 0, 307, 305, 309,
  0, 295, 200, 208, 0, 0, 213, 201, 193, 214, 0, 0, 331, 299, 440, 0, 416, 325, 345, 0, 0, 206,
  209, 444, 0, 410, 501, 540, 0, 0, 316, 334, 418, 0, 413, 208, 203, 0, 0, 320, 292, 224, 219, 0,
  0, 224, 232, 308, 0, 309, 308, 300, 0, 0, 415, 404]

theorem paths_eq : openPaths subDepth (top 198) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 198) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 76 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 85 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 100 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 102 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 104 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 106 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 111 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 113 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 114 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 115 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 118 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 137 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 143 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 198) :=
  covered_of_runs (top_valid 198) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part198
