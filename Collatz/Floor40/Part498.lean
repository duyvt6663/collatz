import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 498 of 530 (184 runs). -/

namespace Collatz.Floor40.Part498

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  68, 36, 100, 20, 84, 52, 116, 12, 76, 108, 2, 66, 34, 98, 82, 50, 114, 10, 74, 42, 106, 26, 90,
  58, 122, 6, 70, 102, 22, 86, 54, 118, 14, 46, 110, 94, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 99,
  19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 119, 31, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  210, 0, 210, 312, 295, 0, 0, 210, 221, 298, 0, 310, 399, 416, 0, 0, 330, 314, 208, 0, 201, 211,
  218, 0, 0, 351, 315, 216, 214, 0, 209, 0, 217, 295, 310, 0, 0, 303, 300, 407, 0, 398, 0, 203,
  205, 328, 0, 292, 210, 214, 0, 0, 301, 307, 213, 0, 214, 432, 441, 0, 0, 307, 307, 322, 0, 303,
  429, 411, 0, 0, 497, 517, 426, 0, 441, 207, 200, 0, 0, 319, 326, 195, 217, 0, 0, 222, 209, 302,
  0, 302, 304, 308, 0, 0, 402, 412, 208, 0, 210, 0, 199, 197, 321, 0, 325, 0, 211, 199, 0, 482,
  504, 425, 0, 404, 406, 407, 0, 0, 297, 326, 218, 0, 211, 299, 299, 0, 0, 318, 321, 401, 0, 411,
  322, 295, 0, 0, 205, 199, 410, 0, 419, 300, 312, 0, 0, 217, 206, 212, 219, 0, 0, 301, 304, 298,
  0, 305, 415, 405, 0, 0, 497, 478, 432, 0, 413, 408, 442, 0, 0, 306, 303, 206, 0, 218, 298, 304,
  0, 0, 418, 432, 537, 0, 511, 505, 504, 0, 0, 619, 594, 297, 0, 304, 422, 391, 0, 0, 509, 518,
  405, 0, 406, 224, 242, 0, 0, 330, 324, 204, 200, 0, 0, 204, 200, 299, 0, 309, 317, 313, 0, 0,
  402, 420, 407, 0, 427, 543, 503, 0, 0, 288, 316, 417, 0, 406, 306, 305, 0, 0, 211, 197, 431, 0,
  419, 326, 329, 0, 0, 401, 407, 306, 0, 297, 203, 204, 0, 0, 298, 301, 207, 0, 197, 329, 329, 0,
  205, 0, 204, 0, 197, 207, 206, 200, 0, 0, 317, 322]

theorem paths_eq : openPaths subDepth (top 498) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 498) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 58 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 72 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 111 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 113 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 114 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 115 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 119 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 123 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 127 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 129 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 131 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 133 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 138 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 140 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 142 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 147 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 152 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 155 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 157 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 160 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 161 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 162 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 164 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 165 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 166 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 170 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 174 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 178 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 179 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 180 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 182 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 183 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 184 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 187 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 188 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 189 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 192 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 193 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 196 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 197 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 211 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 215 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 217 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 222 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 224 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 225 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 226 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 230 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 233 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 235 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 240 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 242 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 244 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 248 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 256 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 258 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 498) :=
  covered_of_runs (top_valid 498) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part498
