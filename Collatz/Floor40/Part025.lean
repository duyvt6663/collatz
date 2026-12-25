import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 25 of 530 (88 runs). -/

namespace Collatz.Floor40.Part025

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 66, 98, 50, 6, 70, 38, 14, 78, 110, 30, 94, 1, 65, 33, 97, 17, 81, 49, 89, 57, 121, 3, 67, 35,
  99, 83, 51, 115, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  201, 0, 200, 311, 307, 0, 204, 0, 220, 208, 0, 204, 324, 318, 0, 0, 215, 223, 201, 0, 212, 412,
  0, 416, 298, 318, 0, 298, 0, 296, 213, 202, 0, 0, 305, 312, 0, 333, 362, 460, 0, 409, 316, 309,
  0, 0, 218, 205, 319, 0, 310, 199, 199, 0, 0, 201, 225, 211, 0, 205, 304, 303, 0, 0, 200, 196,
  200, 210, 0, 0, 298, 332, 316, 0, 305, 412, 411, 0, 201, 0, 210, 308, 315, 0, 0, 198, 211, 0,
  300, 305, 414, 0, 412, 520, 505, 0, 0, 414, 433, 405, 0, 413, 324, 299, 0, 0, 207, 196, 324, 0,
  303, 328, 302, 0, 0, 422, 400, 306, 0, 299, 213, 209, 0, 0, 321, 305, 212, 0, 211, 212, 205, 0]

theorem paths_eq : openPaths subDepth (top 25) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 25) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 74 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 76 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 80 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 82 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 88 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 90 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 92 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 93 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 101 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 103 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 108 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 111 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 116 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 124 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 126 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 130 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 132 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 25) :=
  covered_of_runs (top_valid 25) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part025
