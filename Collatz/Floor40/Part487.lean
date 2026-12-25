import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 487 of 530 (96 runs). -/

namespace Collatz.Floor40.Part487

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 24, 88, 56, 68, 36, 100, 52, 116, 28, 92, 124, 33, 81, 49, 113, 9, 73, 41, 25, 89, 57, 121, 5,
  69, 37, 101, 21, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 7, 39, 103, 23, 87, 55, 119, 15, 79,
  47]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 212, 230, 294, 0, 300, 208, 200, 0, 0, 208, 222, 0, 299, 317, 302, 0, 318, 405, 416, 0, 323,
  347, 0, 0, 231, 200, 205, 215, 0, 0, 324, 303, 199, 203, 0, 209, 0, 214, 202, 0, 219, 304, 297,
  0, 0, 208, 206, 307, 0, 308, 203, 206, 0, 0, 215, 200, 299, 306, 0, 0, 208, 205, 427, 0, 415,
  307, 311, 0, 0, 293, 304, 214, 0, 214, 398, 425, 0, 0, 316, 309, 216, 0, 234, 0, 236, 211, 335,
  0, 305, 195, 210, 0, 0, 299, 296, 316, 0, 314, 401, 416, 0, 0, 424, 409, 303, 0, 321, 414, 407,
  0, 0, 501, 501, 221, 212, 0, 202, 0, 212, 308, 315, 0, 0, 399, 406, 330, 0, 349, 211, 209, 0, 0,
  342, 319, 302, 0, 315, 213, 203, 0, 0, 218, 201]

theorem paths_eq : openPaths subDepth (top 487) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 487) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 41 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 48 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 51 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 56 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 58 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 63 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 65 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 75 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 85 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 94 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 96 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 99 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 100 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 103 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 104 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 107 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 109 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 112 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 138 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 143 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 487) :=
  covered_of_runs (top_valid 487) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part487
