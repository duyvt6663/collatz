import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 215 of 530 (96 runs). -/

namespace Collatz.Floor40.Part215

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  10, 74, 106, 58, 38, 102, 22, 86, 118, 14, 78, 46, 1, 65, 97, 9, 73, 41, 105, 25, 89, 57, 3, 35,
  99, 83, 11, 75, 43, 107, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  215, 216, 0, 0, 321, 312, 216, 198, 0, 199, 207, 0, 0, 204, 207, 295, 0, 318, 410, 428, 0, 0,
  296, 296, 311, 325, 0, 0, 312, 303, 230, 0, 208, 205, 203, 0, 215, 201, 0, 0, 307, 314, 213, 207,
  0, 326, 0, 302, 403, 419, 0, 0, 315, 306, 210, 0, 207, 334, 337, 0, 0, 218, 209, 203, 0, 210,
  208, 0, 202, 0, 201, 195, 307, 0, 303, 0, 215, 202, 0, 211, 208, 321, 0, 323, 312, 311, 0, 0,
  430, 398, 215, 214, 0, 0, 306, 310, 206, 0, 221, 0, 201, 201, 292, 0, 312, 221, 218, 0, 0, 319,
  350, 415, 0, 421, 307, 309, 0, 0, 209, 195, 301, 0, 290, 423, 437, 0, 0, 490, 524, 423, 0, 421,
  395, 426, 0, 0, 333, 303, 211, 0, 194, 351, 313, 0]

theorem paths_eq : openPaths subDepth (top 215) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 215) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 70 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 74 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 79 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 83 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 85 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 100 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 104 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 109 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 111 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 113 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 115 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 120 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 123 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 124 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 127 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 128 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 129 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 131 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 133 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 215) :=
  covered_of_runs (top_valid 215) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part215
