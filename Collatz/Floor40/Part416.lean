import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 416 of 530 (96 runs). -/

namespace Collatz.Floor40.Part416

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 96, 16, 80, 48, 8, 72, 104, 4, 68, 36, 116, 1, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25,
  89, 57, 121, 5, 69, 37, 101, 21, 53, 117, 13, 29, 93, 61, 3, 67, 35, 99, 19, 83, 115, 27, 59, 123]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 310, 307, 213, 0, 205, 299, 305, 0, 0, 410, 423, 315, 0, 305, 0, 205, 203, 298, 0, 314, 0,
  201, 209, 314, 303, 0, 0, 211, 219, 207, 0, 218, 0, 199, 215, 209, 203, 0, 218, 0, 204, 321, 325,
  0, 0, 419, 417, 297, 0, 322, 217, 217, 0, 0, 302, 306, 405, 0, 419, 306, 298, 0, 0, 423, 422,
  530, 0, 489, 303, 307, 0, 0, 404, 404, 308, 0, 304, 215, 219, 0, 0, 301, 338, 220, 0, 201, 459,
  422, 0, 0, 305, 321, 200, 0, 208, 0, 205, 205, 320, 0, 309, 205, 232, 0, 0, 316, 310, 212, 0,
  203, 207, 212, 0, 416, 0, 452, 314, 331, 0, 0, 199, 208, 330, 0, 316, 210, 210, 0, 0, 336, 316,
  214, 229, 0, 192, 0, 226, 0, 208, 219, 315, 0, 311]

theorem paths_eq : openPaths subDepth (top 416) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 416) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 55 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 57 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 74 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 77 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 82 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 84 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 87 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 88 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 97 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 101 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 106 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 108 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 112 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 116 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 118 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 123 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 126 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 131 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 135 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 140 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 143 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 144 := forall_lt_chunk a41 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 416) :=
  covered_of_runs (top_valid 416) paths_eq (by decide) (by decide)
    (fun i hi => a42 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part416
