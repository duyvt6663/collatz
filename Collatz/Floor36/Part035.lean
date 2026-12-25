import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 35 of 52 (146 runs). -/

namespace Collatz.Floor36.Part035

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 40, 104, 24, 88, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 108, 60, 124, 2, 66, 18, 82, 114,
  58, 122, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 105, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117,
  77, 45, 109, 29, 93, 61, 125, 35, 99, 83, 51, 115, 27, 91, 7, 71, 23, 87, 55, 15, 79, 47, 111,
  31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  249, 0, 262, 0, 261, 243, 360, 0, 360, 155, 154, 0, 0, 250, 275, 0, 247, 238, 171, 0, 146, 271,
  267, 0, 0, 370, 382, 479, 0, 474, 371, 353, 0, 0, 254, 252, 383, 0, 368, 239, 264, 0, 0, 348,
  377, 246, 261, 0, 244, 243, 0, 0, 157, 156, 182, 0, 166, 243, 271, 0, 258, 251, 0, 0, 352, 361,
  278, 243, 0, 0, 162, 157, 249, 0, 252, 0, 256, 239, 150, 0, 157, 268, 259, 0, 0, 368, 349, 511,
  0, 458, 372, 384, 0, 0, 240, 270, 369, 0, 395, 259, 261, 0, 0, 364, 345, 248, 252, 0, 258, 267,
  0, 0, 145, 155, 258, 0, 248, 358, 384, 0, 0, 350, 364, 457, 0, 457, 460, 462, 0, 0, 351, 391,
  464, 0, 447, 562, 547, 0, 246, 0, 237, 362, 359, 0, 0, 252, 245, 374, 0, 353, 461, 469, 0, 0,
  338, 367, 259, 0, 269, 251, 0, 267, 157, 148, 0, 247, 0, 256, 359, 356, 0, 0, 247, 254, 146, 153,
  0, 0, 247, 252, 0, 239, 255, 148, 0, 153, 424, 0, 347, 275, 243, 0, 0, 237, 258, 167, 144, 0, 0,
  243, 255, 356, 0, 379, 250, 253, 0, 0, 370, 370, 442, 0, 473, 363, 358, 0, 0, 268, 275]

theorem paths_eq : openPaths subDepth (top 35) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 35) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 25 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 45 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 49 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 85 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 89 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 90 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 94 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 96 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 99 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 103 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 105 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 109 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 114 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 117 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 121 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 123 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 125 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 126 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 134 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 135 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 136 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 140 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 142 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 146 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 149 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 150 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 151 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 154 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 156 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 161 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 165 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 168 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 172 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 178 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 182 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 186 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 189 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 194 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 199 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 201 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 204 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 208 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 210 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 212 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 213 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 217 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 219 := forall_lt_chunk a69 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 35) :=
  covered_of_runs (top_valid 35) paths_eq (by decide) (by decide)
    (fun i hi => a70 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part035
