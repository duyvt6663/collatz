import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 453 of 530 (96 runs). -/

namespace Collatz.Floor40.Part453

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  10, 26, 90, 58, 70, 38, 102, 54, 118, 30, 94, 126, 17, 81, 49, 9, 41, 105, 25, 89, 57, 121, 35,
  83, 51, 115, 11, 75, 43, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  223, 0, 219, 299, 315, 0, 0, 226, 220, 210, 0, 204, 301, 0, 304, 291, 313, 0, 0, 416, 421, 0,
  302, 301, 205, 0, 206, 0, 203, 200, 323, 0, 308, 0, 231, 203, 310, 296, 0, 0, 199, 199, 217, 0,
  229, 0, 202, 225, 206, 195, 0, 0, 312, 317, 470, 0, 417, 310, 312, 0, 0, 202, 198, 300, 0, 325,
  209, 207, 0, 206, 207, 0, 0, 317, 304, 207, 0, 216, 308, 312, 0, 0, 209, 221, 208, 0, 202, 0,
  335, 314, 211, 0, 219, 424, 409, 0, 0, 308, 300, 314, 0, 304, 214, 209, 0, 0, 407, 417, 326, 0,
  308, 209, 215, 0, 212, 0, 212, 306, 300, 0, 0, 210, 199, 320, 0, 312, 313, 301, 0, 0, 412, 431,
  406, 0, 421, 295, 323, 0, 0, 414, 412, 510, 0, 515]

theorem paths_eq : openPaths subDepth (top 453) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 453) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 48 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 53 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 56 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 58 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 63 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 66 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 70 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 74 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 78 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 82 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 86 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 89 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 93 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 94 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 98 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 101 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 106 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 107 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 110 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 114 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 118 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 123 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 126 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 130 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 131 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 132 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 134 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 136 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 140 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 141 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 143 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 453) :=
  covered_of_runs (top_valid 453) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part453
