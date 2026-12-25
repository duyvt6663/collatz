import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 130 of 530 (96 runs). -/

namespace Collatz.Floor40.Part130

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 48, 112, 24, 88, 120, 4, 20, 84, 52, 1, 65, 33, 97, 17, 49, 113, 9, 73, 41, 105, 25,
  89, 57, 121, 5, 69, 37, 21, 85, 53, 117, 77, 45, 109, 29, 3, 35, 99, 19, 83, 51, 115, 11, 75, 43]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  292, 0, 320, 320, 297, 0, 0, 400, 417, 0, 309, 314, 194, 0, 216, 0, 222, 220, 319, 0, 319, 0,
  218, 225, 202, 0, 202, 350, 298, 0, 0, 201, 213, 224, 0, 204, 308, 0, 321, 210, 203, 0, 0, 407,
  412, 316, 0, 321, 264, 210, 0, 211, 0, 199, 350, 309, 0, 0, 213, 229, 309, 0, 308, 315, 296, 0,
  0, 413, 400, 417, 0, 396, 314, 306, 0, 0, 411, 404, 501, 0, 497, 331, 300, 0, 0, 202, 203, 192,
  0, 208, 0, 291, 316, 202, 0, 202, 419, 405, 0, 0, 301, 305, 216, 201, 0, 0, 297, 307, 206, 0,
  209, 234, 203, 0, 0, 211, 204, 222, 201, 0, 0, 299, 316, 410, 0, 411, 312, 302, 0, 0, 209, 216,
  304, 0, 303, 331, 339, 0, 0, 230, 207, 202, 0, 218]

theorem paths_eq : openPaths subDepth (top 130) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 130) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 69 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 71 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 73 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 77 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 117 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 143 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 130) :=
  covered_of_runs (top_valid 130) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part130
