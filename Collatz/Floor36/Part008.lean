import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 8 of 52 (118 runs). -/

namespace Collatz.Floor36.Part008

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76, 44,
  108, 28, 92, 60, 124, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 110, 62, 126, 3, 67, 35, 51, 115,
  11, 75, 43, 107, 27, 91, 59, 123, 15, 79, 31, 95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 355, 347, 240, 0, 270, 236, 242, 0, 0, 154, 186, 262, 0, 256, 368, 359, 0, 0, 470, 475, 353,
  0, 354, 266, 248, 0, 0, 378, 368, 254, 0, 241, 245, 255, 0, 0, 151, 153, 249, 0, 252, 0, 258,
  246, 363, 0, 368, 438, 461, 0, 0, 361, 355, 244, 0, 251, 362, 364, 0, 0, 385, 382, 481, 0, 475,
  583, 544, 0, 0, 451, 452, 487, 0, 458, 344, 351, 0, 0, 243, 250, 390, 0, 346, 0, 247, 251, 144,
  0, 147, 245, 255, 0, 0, 342, 373, 480, 0, 457, 398, 358, 0, 0, 245, 284, 394, 0, 383, 249, 253,
  0, 0, 362, 365, 255, 266, 0, 244, 260, 0, 0, 166, 160, 0, 358, 355, 272, 0, 249, 267, 250, 0, 0,
  146, 155, 255, 0, 253, 371, 358, 0, 0, 469, 452, 362, 0, 383, 250, 265, 0, 0, 354, 378, 267, 0,
  241, 255, 265, 0, 0, 151, 155, 0, 259, 259, 152, 0, 173, 364, 0, 398, 254, 252, 0, 0, 240, 248]

theorem paths_eq : openPaths subDepth (top 8) = paths := by decide +kernel

theorem paths_len : paths.length = 59 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 8) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 21 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 24 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 48 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 49 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 52 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 54 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 57 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 61 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 67 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 70 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 71 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 72 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 74 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 75 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 79 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 81 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 85 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 90 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 94 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 96 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 98 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 99 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 103 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 105 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 108 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 112 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 114 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 118 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 124 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 126 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 130 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 135 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 138 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 142 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 143 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 144 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 147 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 151 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 153 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 157 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 163 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 167 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 170 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 172 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 177 := forall_lt_chunk a59 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 8) :=
  covered_of_runs (top_valid 8) paths_eq (by decide) (by decide)
    (fun i hi => a60 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part008
