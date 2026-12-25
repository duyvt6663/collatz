import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 238 of 530 (96 runs). -/

namespace Collatz.Floor40.Part238

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 34, 98, 82, 70, 38, 102, 14, 46, 110, 62, 126, 1, 65, 33, 97, 81, 49, 113, 25, 89, 121, 3, 67,
  35, 99, 19, 83, 115, 107, 27, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  221, 0, 201, 0, 220, 208, 289, 0, 311, 0, 216, 249, 0, 208, 204, 332, 0, 305, 208, 205, 0, 309,
  0, 311, 0, 405, 422, 309, 0, 317, 210, 0, 220, 309, 304, 0, 0, 211, 224, 310, 0, 313, 334, 301,
  0, 0, 398, 448, 200, 204, 0, 0, 299, 308, 217, 0, 208, 0, 213, 205, 302, 0, 317, 0, 201, 206,
  409, 424, 0, 0, 303, 308, 205, 0, 206, 315, 316, 0, 0, 216, 204, 303, 0, 308, 0, 209, 210, 248,
  0, 216, 208, 193, 0, 229, 0, 231, 292, 311, 0, 0, 411, 400, 501, 0, 494, 315, 302, 0, 0, 456,
  414, 297, 0, 318, 229, 196, 0, 0, 422, 405, 298, 0, 298, 219, 205, 0, 0, 332, 297, 299, 0, 306,
  423, 410, 0, 214, 0, 207, 307, 318, 0, 0, 207, 215]

theorem paths_eq : openPaths subDepth (top 238) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 238) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 25 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 96 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 100 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 101 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 102 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 104 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 105 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 109 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 118 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 127 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 129 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 133 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 238) :=
  covered_of_runs (top_valid 238) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part238
