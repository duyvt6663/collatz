import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 38 of 52 (118 runs). -/

namespace Collatz.Floor36.Part038

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 16, 80, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 12, 76, 44,
  108, 28, 92, 60, 124, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 30, 94, 62, 3, 67, 19, 83, 115,
  11, 75, 43, 107, 27, 91, 59, 123, 15, 47, 111, 31, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  148, 148, 0, 0, 246, 245, 0, 257, 244, 374, 0, 366, 0, 251, 253, 247, 0, 267, 153, 151, 0, 0,
  248, 241, 361, 0, 368, 459, 457, 0, 0, 346, 343, 259, 0, 247, 356, 349, 0, 0, 237, 252, 390, 0,
  370, 370, 363, 0, 0, 449, 457, 253, 262, 0, 0, 359, 352, 250, 0, 239, 246, 274, 0, 0, 362, 357,
  380, 0, 358, 451, 464, 0, 0, 433, 467, 348, 0, 345, 475, 455, 0, 0, 592, 563, 270, 260, 0, 0,
  361, 351, 356, 0, 350, 467, 463, 0, 0, 150, 161, 259, 0, 257, 364, 341, 0, 0, 251, 246, 268, 0,
  264, 154, 152, 0, 348, 345, 0, 0, 244, 253, 246, 0, 241, 163, 151, 0, 0, 250, 247, 0, 245, 247,
  361, 0, 409, 0, 252, 257, 253, 0, 249, 159, 165, 0, 0, 258, 253, 339, 0, 384, 446, 459, 0, 0,
  396, 362, 255, 0, 252, 350, 345, 0, 247, 283, 0, 248, 0, 247, 360, 376, 0, 0, 155, 142, 252, 0,
  248]

theorem paths_eq : openPaths subDepth (top 38) = paths := by decide +kernel

theorem paths_len : paths.length = 59 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 38) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 7 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 42 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 45 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 49 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 52 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 64 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 75 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 78 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 79 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 82 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 83 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 84 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 88 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 90 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 93 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 94 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 99 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 102 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 106 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 110 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 114 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 118 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 122 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 127 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 131 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 134 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 146 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 150 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 151 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 154 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 156 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 159 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 162 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 167 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 169 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 174 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 177 := forall_lt_chunk a58 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 38) :=
  covered_of_runs (top_valid 38) paths_eq (by decide) (by decide)
    (fun i hi => a59 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part038
