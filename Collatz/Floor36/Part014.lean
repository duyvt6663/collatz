import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 14 of 52 (118 runs). -/

namespace Collatz.Floor36.Part014

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 28, 92, 60, 2, 66, 34, 98, 18, 82, 50, 114, 10, 42, 106, 26, 90, 43, 107, 91, 59, 123, 7, 71,
  39, 103, 23, 87, 55, 119, 15, 79, 31, 95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 361, 347, 257, 0, 266, 260, 242, 0, 400, 0, 366, 245, 249, 0, 0, 446, 444, 416, 0, 357, 458,
  471, 0, 0, 547, 556, 359, 0, 342, 480, 484, 0, 0, 383, 369, 245, 0, 247, 446, 473, 0, 0, 361,
  342, 244, 0, 239, 363, 384, 0, 0, 364, 378, 454, 0, 447, 149, 148, 0, 0, 254, 268, 374, 0, 369,
  248, 245, 0, 0, 252, 282, 154, 0, 154, 374, 0, 352, 252, 285, 0, 0, 265, 244, 354, 375, 0, 0,
  252, 263, 260, 0, 259, 150, 149, 0, 0, 355, 339, 258, 0, 244, 479, 483, 0, 0, 356, 339, 254, 0,
  289, 0, 243, 247, 377, 0, 360, 158, 146, 0, 0, 255, 251, 246, 0, 239, 159, 148, 0, 254, 0, 260,
  369, 370, 0, 0, 247, 253, 275, 0, 250, 359, 353, 0, 0, 377, 357, 457, 0, 479, 140, 163, 0, 0,
  252, 258, 382, 0, 357, 248, 242, 0, 0, 244, 251, 157, 0, 147, 357, 0, 351, 255, 268, 0, 0, 245,
  253]

theorem paths_eq : openPaths subDepth (top 14) = paths := by decide +kernel

theorem paths_len : paths.length = 59 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 14) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 18 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 21 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 22 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 25 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 26 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 27 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 30 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 31 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 34 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 36 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 39 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 40 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 43 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 45 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 48 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 52 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 54 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 56 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 61 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 63 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 66 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 71 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 75 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 78 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 82 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 84 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 88 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 92 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 97 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 99 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 102 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 103 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 106 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 108 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 113 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 116 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 125 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 131 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 133 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 145 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 147 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 149 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 154 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 156 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 164 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 168 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 171 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 176 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 177 := forall_lt_chunk a57 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 14) :=
  covered_of_runs (top_valid 14) paths_eq (by decide) (by decide)
    (fun i hi => a58 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part014
