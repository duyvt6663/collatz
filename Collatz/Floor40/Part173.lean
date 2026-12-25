import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 173 of 530 (96 runs). -/

namespace Collatz.Floor40.Part173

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
  0, 203, 216, 302, 0, 300, 206, 213, 0, 293, 0, 305, 222, 212, 0, 0, 441, 407, 314, 0, 306, 206,
  213, 0, 230, 0, 220, 324, 294, 0, 0, 430, 435, 331, 0, 319, 208, 203, 0, 0, 347, 299, 516, 0,
  515, 397, 407, 0, 0, 417, 425, 316, 0, 292, 304, 336, 0, 0, 208, 203, 211, 0, 208, 0, 313, 297,
  204, 0, 205, 419, 446, 0, 0, 312, 303, 210, 0, 210, 306, 297, 0, 208, 0, 200, 200, 0, 215, 0,
  315, 303, 418, 0, 432, 306, 315, 0, 0, 221, 217, 313, 0, 331, 225, 211, 0, 0, 205, 232, 0, 207,
  213, 212, 195, 0, 0, 335, 333, 226, 0, 213, 339, 303, 0, 0, 307, 309, 309, 0, 308, 433, 417, 0,
  0, 201, 229, 322, 0, 308, 224, 201, 0, 0, 212, 218]

theorem paths_eq : openPaths subDepth (top 173) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 173) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 45 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 46 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 49 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 53 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 65 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 126 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 129 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 142 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 173) :=
  covered_of_runs (top_valid 173) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part173
