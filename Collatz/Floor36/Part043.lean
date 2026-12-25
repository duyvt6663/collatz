import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 43 of 52 (146 runs). -/

namespace Collatz.Floor36.Part043

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 108, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 26, 90, 58, 38, 102, 86, 54, 118, 30,
  94, 5, 69, 21, 85, 117, 61, 125, 11, 43, 107, 27, 91, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79,
  111, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 242, 249, 358, 0, 349, 370, 353, 0, 0, 464, 461, 269, 238, 0, 0, 355, 371, 261, 0, 271, 250,
  256, 0, 0, 358, 371, 360, 0, 381, 460, 482, 0, 0, 495, 470, 352, 0, 359, 449, 461, 0, 0, 556,
  566, 239, 0, 254, 147, 146, 0, 0, 243, 250, 362, 0, 361, 460, 469, 0, 0, 343, 380, 263, 0, 268,
  353, 379, 0, 0, 254, 270, 352, 0, 358, 0, 264, 245, 0, 268, 256, 141, 0, 147, 264, 249, 0, 0,
  370, 378, 373, 0, 346, 457, 466, 0, 0, 151, 152, 257, 0, 261, 371, 339, 0, 0, 273, 266, 251, 0,
  236, 148, 149, 0, 355, 368, 0, 0, 261, 246, 266, 0, 264, 245, 253, 0, 0, 151, 158, 266, 246, 0,
  0, 377, 359, 250, 0, 253, 0, 149, 167, 246, 0, 253, 157, 155, 0, 0, 273, 248, 0, 259, 264, 368,
  0, 363, 0, 247, 248, 177, 0, 172, 259, 258, 0, 263, 276, 0, 265, 0, 248, 358, 373, 0, 0, 161,
  159, 263, 0, 249, 249, 0, 251, 176, 152, 0, 0, 253, 248, 348, 0, 364, 515, 473, 0, 0, 363, 351,
  265, 0, 240, 367, 360, 0, 0, 249, 249, 361, 0, 345, 0, 267, 258, 0, 258, 253, 157, 0, 150]

theorem paths_eq : openPaths subDepth (top 43) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 43) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 20 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 27 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 31 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 34 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 35 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 36 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 39 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 40 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 43 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 44 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 45 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 52 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 54 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 57 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 58 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 61 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 63 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 66 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 70 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 72 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 76 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 80 := forall_lt_chunk a29 (by decide +kernel)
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
theorem a44 : A 130 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 134 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 145 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 151 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 153 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 161 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 165 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 168 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 179 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 183 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 188 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 191 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 192 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 193 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 196 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 198 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 201 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 205 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 207 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 211 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 215 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 219 := forall_lt_chunk a69 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 43) :=
  covered_of_runs (top_valid 43) paths_eq (by decide) (by decide)
    (fun i hi => a70 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part043
