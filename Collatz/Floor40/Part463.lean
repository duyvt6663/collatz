import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 463 of 530 (96 runs). -/

namespace Collatz.Floor40.Part463

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  68, 36, 100, 12, 76, 44, 108, 28, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 26, 90,
  58, 122, 6, 70, 102, 54, 14, 78, 46, 110, 30, 94, 62, 17, 49, 113, 9, 73, 89, 57, 121, 77, 45,
  109, 29]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  215, 0, 217, 310, 322, 0, 0, 218, 198, 315, 311, 0, 0, 208, 201, 434, 0, 419, 314, 325, 0, 0,
  222, 210, 204, 202, 0, 0, 310, 306, 416, 0, 422, 293, 310, 0, 0, 211, 207, 314, 0, 309, 489, 496,
  0, 0, 394, 406, 429, 0, 409, 308, 328, 0, 0, 305, 323, 198, 0, 193, 214, 203, 0, 310, 0, 302,
  198, 200, 0, 0, 411, 416, 325, 0, 330, 214, 203, 0, 0, 304, 312, 196, 213, 0, 231, 218, 0, 306,
  0, 309, 432, 413, 0, 0, 298, 308, 205, 0, 216, 317, 304, 0, 0, 210, 199, 209, 0, 218, 201, 0,
  201, 0, 203, 200, 298, 0, 340, 212, 204, 0, 0, 305, 312, 302, 0, 313, 316, 320, 0, 0, 418, 418,
  196, 0, 200, 303, 317, 0, 0, 211, 209, 194, 0, 197]

theorem paths_eq : openPaths subDepth (top 463) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 463) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 48 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 52 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 60 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 65 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 79 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 81 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 85 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 89 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 91 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 95 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 103 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 112 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 116 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 121 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 123 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 126 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 130 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 131 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 136 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 141 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 463) :=
  covered_of_runs (top_valid 463) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part463
