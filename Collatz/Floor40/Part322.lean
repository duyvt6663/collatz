import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 322 of 530 (96 runs). -/

namespace Collatz.Floor40.Part322

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 116, 108,
  28, 60, 124, 2, 66, 34, 98, 82, 50, 114, 26, 90, 122, 3, 35, 99, 83, 71, 39, 103, 15, 47, 111,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 196, 218, 307, 0, 294, 0, 195, 225, 201, 0, 217, 321, 312, 0, 0, 327, 302, 413, 0, 398, 419,
  414, 0, 0, 488, 509, 317, 0, 314, 400, 442, 0, 0, 312, 300, 201, 0, 205, 407, 411, 0, 0, 306,
  311, 423, 0, 437, 323, 312, 0, 0, 208, 207, 303, 0, 310, 229, 207, 0, 0, 317, 303, 217, 210, 0,
  0, 199, 195, 223, 0, 198, 0, 206, 201, 309, 0, 306, 218, 208, 0, 0, 307, 294, 314, 0, 308, 448,
  423, 0, 215, 0, 218, 321, 327, 0, 0, 204, 221, 204, 231, 0, 0, 315, 295, 198, 208, 0, 0, 199,
  205, 210, 206, 0, 0, 304, 305, 248, 219, 0, 246, 201, 0, 0, 315, 329, 202, 0, 208, 0, 297, 328,
  415, 453, 0, 0, 347, 311, 0, 223, 204, 334, 0, 304]

theorem paths_eq : openPaths subDepth (top 322) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 322) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 26 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 27 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 30 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 31 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 35 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 49 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 125 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 130 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 132 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 137 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 141 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 322) :=
  covered_of_runs (top_valid 322) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part322
