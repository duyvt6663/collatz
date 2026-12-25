import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 441 of 530 (96 runs). -/

namespace Collatz.Floor40.Part441

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  10, 42, 106, 90, 6, 70, 22, 54, 118, 78, 46, 110, 1, 33, 97, 9, 73, 41, 105, 89, 57, 121, 3, 67,
  35, 115, 11, 75, 43, 107, 27, 91, 123, 7, 71, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  221, 0, 209, 0, 201, 223, 328, 0, 300, 0, 219, 204, 0, 316, 309, 221, 0, 198, 327, 0, 325, 0,
  428, 445, 297, 0, 297, 0, 222, 226, 305, 0, 298, 203, 205, 0, 201, 0, 233, 0, 212, 211, 310, 0,
  297, 0, 207, 214, 292, 0, 298, 301, 314, 0, 0, 422, 424, 214, 226, 0, 0, 299, 332, 209, 0, 210,
  0, 304, 302, 228, 0, 209, 198, 210, 0, 203, 0, 199, 410, 421, 0, 0, 339, 314, 205, 0, 219, 333,
  316, 0, 0, 197, 232, 312, 0, 311, 0, 221, 208, 222, 0, 196, 308, 322, 0, 201, 0, 203, 209, 218,
  0, 0, 295, 308, 319, 0, 304, 410, 427, 0, 0, 442, 412, 506, 0, 494, 318, 327, 0, 0, 417, 403,
  315, 0, 308, 202, 213, 0, 0, 437, 428, 312, 0, 305]

theorem paths_eq : openPaths subDepth (top 441) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 441) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 42 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 78 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 99 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 103 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 108 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 113 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 116 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 118 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 121 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 122 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 123 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 125 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 126 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 130 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 131 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 139 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 140 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 143 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 441) :=
  covered_of_runs (top_valid 441) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part441
