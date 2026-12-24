import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 34 of 52 (146 runs). -/

namespace Collatz.Floor36.Part034

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 48, 112, 4, 36, 100, 20, 84, 12, 76, 44, 108, 28, 92, 60, 124, 18, 82, 10, 42, 106,
  26, 90, 1, 33, 97, 17, 81, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 101, 21, 85, 53, 117, 13, 77,
  45, 109, 29, 93, 61, 125, 51, 115, 11, 75, 107, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 79, 47,
  111, 31, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 368, 351, 243, 0, 253, 248, 264, 0, 0, 150, 163, 289, 0, 255, 254, 0, 243, 0, 239, 258, 373,
  0, 361, 155, 151, 0, 0, 247, 248, 0, 352, 359, 256, 0, 254, 468, 462, 0, 0, 375, 349, 252, 0,
  246, 179, 153, 0, 0, 261, 244, 342, 0, 372, 0, 271, 244, 156, 0, 161, 266, 0, 252, 0, 248, 247,
  352, 0, 354, 148, 154, 0, 0, 244, 252, 243, 0, 261, 0, 270, 257, 358, 0, 372, 164, 155, 0, 0,
  251, 251, 0, 355, 355, 249, 0, 252, 466, 448, 0, 0, 348, 357, 244, 0, 251, 163, 164, 0, 0, 243,
  255, 360, 0, 349, 257, 263, 0, 0, 355, 349, 261, 254, 0, 0, 249, 253, 372, 0, 352, 353, 356, 0,
  0, 450, 476, 555, 0, 568, 467, 450, 0, 0, 454, 466, 356, 0, 355, 242, 265, 0, 0, 375, 348, 383,
  0, 358, 457, 468, 0, 0, 149, 145, 244, 0, 246, 259, 260, 0, 0, 344, 348, 258, 240, 0, 255, 260,
  0, 0, 170, 165, 258, 0, 249, 366, 358, 0, 0, 155, 148, 249, 0, 252, 248, 238, 0, 0, 374, 351,
  366, 0, 363, 451, 468, 0, 238, 0, 236, 366, 355, 0, 0, 231, 253, 262, 0, 243, 167, 153, 0]

theorem paths_eq : openPaths subDepth (top 34) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 34) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 29 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 64 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 75 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 80 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 83 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 88 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 91 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 93 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 96 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 97 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 101 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 104 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 109 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 111 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 114 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 118 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 120 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 125 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 128 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 130 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 133 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 134 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 135 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 137 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 138 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 142 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 143 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 144 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 147 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 151 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 153 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 156 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 162 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 166 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 170 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 172 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 178 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 182 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 184 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 189 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 193 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 197 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 200 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 201 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 202 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 206 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 208 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 212 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 216 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 219 := forall_lt_chunk a68 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 34) :=
  covered_of_runs (top_valid 34) paths_eq (by decide) (by decide)
    (fun i hi => a69 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part034
