import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 175 of 530 (96 runs). -/

namespace Collatz.Floor40.Part175

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  34, 98, 18, 82, 114, 10, 74, 42, 6, 70, 102, 54, 5, 69, 37, 101, 21, 85, 53, 93, 61, 125, 67, 35,
  99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 79, 31, 95,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  211, 204, 0, 0, 306, 310, 415, 0, 412, 304, 326, 0, 309, 0, 313, 318, 294, 0, 0, 200, 205, 225,
  0, 212, 229, 0, 206, 297, 318, 0, 198, 0, 212, 204, 0, 208, 0, 294, 314, 409, 0, 403, 295, 312,
  0, 0, 217, 222, 306, 0, 318, 216, 216, 0, 0, 216, 208, 200, 0, 203, 305, 312, 0, 0, 205, 212,
  233, 202, 0, 0, 327, 297, 209, 0, 203, 311, 296, 0, 0, 399, 414, 306, 0, 305, 198, 197, 0, 0,
  318, 299, 397, 0, 416, 494, 516, 0, 0, 411, 422, 439, 0, 386, 300, 303, 0, 0, 199, 227, 312, 0,
  313, 208, 207, 0, 0, 304, 318, 325, 0, 310, 403, 411, 0, 215, 0, 192, 307, 299, 0, 0, 224, 212,
  200, 215, 0, 202, 214, 0, 0, 312, 305, 246, 210, 0]

theorem paths_eq : openPaths subDepth (top 175) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 175) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 64 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 75 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 79 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 88 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 92 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 93 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 94 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 97 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 98 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 121 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 133 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 175) :=
  covered_of_runs (top_valid 175) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part175
