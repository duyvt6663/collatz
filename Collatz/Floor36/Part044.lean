import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 44 of 52 (146 runs). -/

namespace Collatz.Floor36.Part044

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  48, 112, 8, 72, 104, 56, 120, 2, 66, 98, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 14, 78, 30,
  94, 126, 17, 81, 73, 41, 105, 25, 89, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 61, 125, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 47,
  111, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  156, 156, 0, 0, 247, 254, 263, 0, 247, 351, 364, 0, 243, 0, 282, 245, 0, 258, 150, 159, 0, 300,
  0, 244, 362, 375, 0, 228, 0, 255, 236, 0, 258, 174, 158, 0, 0, 449, 456, 356, 0, 350, 261, 246,
  0, 0, 383, 357, 255, 0, 246, 360, 355, 0, 0, 149, 152, 270, 0, 253, 180, 0, 146, 240, 253, 0,
  272, 239, 0, 0, 368, 364, 239, 243, 0, 165, 0, 147, 255, 262, 0, 0, 248, 246, 338, 0, 352, 240,
  246, 0, 0, 235, 266, 165, 0, 152, 155, 0, 175, 256, 259, 0, 0, 352, 358, 250, 0, 239, 386, 373,
  0, 0, 468, 469, 348, 0, 357, 247, 247, 0, 0, 357, 384, 259, 0, 252, 252, 308, 0, 0, 152, 155,
  239, 0, 254, 0, 242, 272, 361, 0, 381, 244, 243, 0, 0, 379, 340, 440, 0, 446, 361, 350, 0, 0,
  246, 254, 451, 0, 466, 357, 371, 0, 0, 461, 475, 573, 0, 551, 371, 369, 0, 0, 458, 474, 354, 0,
  356, 263, 245, 0, 0, 441, 465, 348, 0, 353, 255, 246, 0, 0, 357, 350, 238, 0, 251, 364, 367, 0,
  0, 152, 157, 264, 0, 244, 242, 0, 273, 165, 150, 0, 248, 0, 258, 349, 346, 0, 0, 255, 240]

theorem paths_eq : openPaths subDepth (top 44) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 44) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 37 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 55 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 86 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 88 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 99 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 103 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 105 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 108 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 112 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 113 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 114 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 117 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 121 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 123 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 127 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 132 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 137 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 140 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 142 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 146 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 149 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 150 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 154 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 156 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 158 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 159 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 163 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 164 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 165 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 167 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 168 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 172 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 173 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 174 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 177 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 181 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 182 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 183 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 186 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 190 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 192 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 195 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 199 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 203 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 207 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 212 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 214 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 218 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 219 := forall_lt_chunk a70 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 44) :=
  covered_of_runs (top_valid 44) paths_eq (by decide) (by decide)
    (fun i hi => a71 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part044
