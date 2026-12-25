import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 2 of 530 (96 runs). -/

namespace Collatz.Floor40.Part002

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 80, 112, 40, 104, 24, 88, 56, 12, 76, 44, 124, 1, 65, 33, 97, 17, 81, 49, 113, 9, 41, 105,
  25, 89, 57, 121, 69, 37, 101, 21, 13, 77, 45, 109, 29, 61, 125, 3, 67, 35, 11, 75, 43, 107, 27,
  91, 123]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  205, 210, 0, 0, 301, 298, 201, 209, 0, 306, 296, 0, 0, 225, 216, 314, 0, 318, 423, 492, 0, 0,
  325, 314, 302, 0, 302, 221, 224, 0, 0, 215, 204, 205, 209, 0, 209, 213, 0, 0, 301, 307, 295, 0,
  331, 431, 414, 0, 0, 409, 420, 322, 0, 311, 412, 413, 0, 0, 506, 504, 224, 0, 202, 0, 209, 208,
  310, 0, 317, 395, 397, 0, 0, 307, 314, 209, 0, 228, 314, 311, 0, 220, 0, 226, 316, 308, 0, 0,
  244, 201, 214, 0, 196, 316, 305, 0, 0, 218, 199, 419, 0, 407, 302, 313, 0, 0, 221, 200, 206, 204,
  0, 0, 309, 315, 316, 0, 293, 207, 212, 0, 0, 197, 198, 0, 409, 401, 305, 0, 312, 190, 211, 0, 0,
  315, 327, 227, 0, 227, 307, 306, 0, 217, 0, 199]

theorem paths_eq : openPaths subDepth (top 2) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 2) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 50 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 53 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 88 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 101 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 103 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 121 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 2) :=
  covered_of_runs (top_valid 2) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part002
