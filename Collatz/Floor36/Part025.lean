import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 25 of 52 (146 runs). -/

namespace Collatz.Floor36.Part025

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 40, 104, 24, 88, 56, 120, 4, 68, 36, 52, 116, 12, 76, 44, 108,
  28, 92, 60, 124, 2, 66, 18, 82, 114, 10, 74, 42, 106, 26, 90, 58, 122, 22, 86, 14, 46, 110, 30,
  94, 53, 117, 13, 77, 45, 61, 125, 67, 35, 99, 19, 83, 7, 71, 39, 55, 119, 15, 79, 47, 111, 31,
  95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  345, 0, 376, 247, 268, 0, 0, 455, 436, 350, 0, 349, 349, 372, 0, 0, 463, 460, 568, 0, 585, 491,
  469, 0, 0, 249, 264, 257, 240, 0, 0, 358, 351, 436, 0, 453, 366, 359, 0, 0, 257, 238, 361, 0,
  379, 360, 364, 0, 0, 252, 257, 251, 0, 242, 151, 157, 0, 0, 294, 260, 351, 0, 377, 451, 470, 0,
  0, 354, 355, 259, 0, 283, 353, 396, 0, 0, 276, 264, 245, 0, 246, 148, 153, 0, 0, 160, 154, 251,
  0, 246, 245, 0, 274, 346, 359, 0, 248, 0, 258, 247, 255, 0, 0, 157, 157, 253, 0, 285, 363, 344,
  0, 0, 456, 456, 352, 0, 357, 266, 256, 0, 0, 366, 357, 257, 238, 0, 0, 157, 158, 0, 256, 245,
  241, 257, 0, 0, 382, 356, 157, 0, 164, 244, 268, 0, 0, 254, 249, 151, 0, 143, 356, 361, 0, 0,
  266, 237, 250, 0, 256, 149, 160, 0, 0, 264, 237, 244, 262, 0, 0, 361, 365, 249, 0, 271, 245, 247,
  0, 0, 151, 144, 366, 354, 0, 0, 258, 252, 249, 0, 251, 155, 152, 0, 0, 253, 252, 346, 0, 371,
  465, 462, 0, 0, 395, 348, 246, 0, 242, 346, 353, 0, 0, 266, 248, 252, 0, 232, 159, 161, 0]

theorem paths_eq : openPaths subDepth (top 25) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 25) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 21 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 22 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 26 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 31 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 33 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 35 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 36 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 40 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 42 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 45 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 49 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 53 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 58 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 60 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 63 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 64 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 67 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 69 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 72 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 76 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 80 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 86 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 90 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 93 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 96 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 100 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 105 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 108 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 112 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 113 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 114 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 117 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 123 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 128 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 132 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 136 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 138 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 142 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 147 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 151 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 155 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 159 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 164 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 169 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 180 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 184 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 188 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 193 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 195 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 198 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 199 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 202 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 204 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 207 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 211 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 215 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 219 := forall_lt_chunk a68 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 25) :=
  covered_of_runs (top_valid 25) paths_eq (by decide) (by decide)
    (fun i hi => a69 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part025
