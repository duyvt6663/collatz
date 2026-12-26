import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 359 of 530 (96 runs). -/

namespace Collatz.Floor40.Part359

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  74, 26, 90, 122, 6, 38, 102, 54, 118, 30, 94, 62, 17, 81, 113, 73, 41, 105, 25, 89, 57, 121, 99,
  19, 51, 115, 11, 75, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 201, 210, 0, 197, 206, 325, 0, 308, 0, 202, 213, 339, 0, 314, 0, 426, 424, 301, 0, 300, 219,
  0, 227, 314, 312, 0, 313, 0, 324, 232, 200, 0, 0, 206, 217, 0, 203, 211, 297, 0, 311, 0, 218,
  207, 223, 204, 0, 0, 316, 305, 212, 0, 193, 300, 314, 0, 0, 407, 421, 305, 0, 299, 211, 208, 0,
  228, 0, 212, 207, 203, 0, 213, 0, 207, 340, 315, 0, 0, 204, 205, 312, 0, 308, 0, 207, 214, 205,
  0, 200, 304, 318, 0, 0, 299, 310, 450, 0, 416, 195, 210, 0, 0, 317, 306, 301, 0, 316, 411, 438,
  0, 227, 0, 212, 314, 306, 0, 0, 214, 199, 300, 0, 312, 218, 227, 0, 0, 405, 400, 296, 0, 342,
  308, 321, 0, 0, 429, 426, 489, 0, 508, 414, 401, 0]

theorem paths_eq : openPaths subDepth (top 359) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 359) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 98 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 100 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 104 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 107 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 109 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 113 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 115 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 120 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 123 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 127 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 128 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 131 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 133 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 137 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 138 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 140 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 142 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 359) :=
  covered_of_runs (top_valid 359) paths_eq (by decide) (by decide)
    (fun i hi => a45 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part359
