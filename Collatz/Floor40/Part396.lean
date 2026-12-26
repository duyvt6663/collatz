import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 396 of 530 (96 runs). -/

namespace Collatz.Floor40.Part396

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 72, 40, 104, 24, 88, 56, 120, 4, 36, 100, 84, 12, 76, 44, 108,
  92, 60, 124, 2, 66, 98, 10, 74, 42, 106, 26, 90, 58, 11, 75, 107, 59, 39, 103, 23, 87, 119, 15,
  79, 47]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  306, 0, 300, 207, 190, 0, 0, 425, 423, 330, 0, 303, 332, 320, 0, 0, 422, 406, 511, 0, 509, 407,
  411, 0, 214, 0, 226, 305, 318, 0, 0, 208, 199, 296, 0, 301, 426, 419, 0, 0, 289, 303, 200, 0,
  212, 211, 217, 0, 222, 0, 210, 314, 291, 0, 217, 0, 210, 218, 0, 204, 302, 313, 0, 0, 303, 313,
  408, 0, 402, 0, 216, 197, 306, 0, 300, 244, 215, 0, 0, 201, 207, 325, 0, 304, 0, 228, 196, 316,
  292, 0, 0, 433, 404, 306, 0, 306, 209, 220, 0, 0, 310, 305, 200, 0, 213, 206, 206, 0, 0, 201,
  217, 295, 0, 300, 0, 207, 202, 0, 219, 210, 205, 0, 215, 315, 308, 0, 0, 404, 418, 295, 0, 294,
  0, 326, 316, 309, 0, 311, 202, 209, 0, 0, 215, 207]

theorem paths_eq : openPaths subDepth (top 396) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 396) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 18 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 20 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 36 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 37 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 41 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 95 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 134 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 137 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 142 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 396) :=
  covered_of_runs (top_valid 396) paths_eq (by decide) (by decide)
    (fun i hi => a45 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part396
