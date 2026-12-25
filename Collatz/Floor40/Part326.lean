import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 326 of 530 (88 runs). -/

namespace Collatz.Floor40.Part326

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 8, 72, 40, 104, 24, 88, 56, 10, 74, 42, 106, 90, 58, 122, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 9, 73, 105, 57, 37, 101, 21, 85, 117, 13, 77, 45]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  210, 0, 200, 293, 299, 0, 202, 0, 216, 0, 304, 304, 407, 0, 412, 314, 315, 0, 0, 219, 201, 297,
  0, 318, 206, 218, 0, 0, 216, 206, 197, 211, 0, 0, 304, 308, 318, 0, 302, 400, 413, 0, 233, 0,
  217, 305, 324, 0, 0, 204, 198, 198, 202, 0, 0, 302, 311, 210, 0, 213, 300, 335, 0, 0, 429, 429,
  314, 0, 308, 204, 215, 0, 0, 313, 316, 427, 0, 417, 505, 498, 0, 0, 414, 405, 438, 0, 415, 316,
  320, 0, 0, 203, 222, 302, 0, 330, 204, 0, 213, 327, 312, 0, 237, 0, 207, 214, 0, 216, 226, 230,
  0, 0, 317, 303, 400, 0, 404, 349, 299, 0, 301, 0, 309, 304, 309, 0, 0, 208, 224, 227, 0, 200]

theorem paths_eq : openPaths subDepth (top 326) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 326) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 75 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 77 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 82 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 86 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 88 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 93 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 96 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 105 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 113 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 124 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 129 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 132 := forall_lt_chunk a41 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 326) :=
  covered_of_runs (top_valid 326) paths_eq (by decide) (by decide)
    (fun i hi => a42 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part326
