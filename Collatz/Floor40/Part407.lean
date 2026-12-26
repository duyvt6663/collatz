import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 407 of 530 (188 runs). -/

namespace Collatz.Floor40.Part407

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 80, 48, 112, 8, 40, 104, 68, 36, 100, 20, 2, 34, 98, 18, 82, 50, 114, 10, 74, 42, 122, 6,
  70, 38, 102, 22, 86, 54, 118, 14, 78, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  67, 35, 99, 19, 51, 115, 27, 91, 59, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  204, 0, 217, 309, 319, 0, 0, 293, 334, 308, 0, 315, 406, 404, 0, 0, 212, 203, 215, 208, 0, 0,
  309, 313, 0, 228, 202, 306, 0, 302, 199, 198, 0, 0, 193, 230, 0, 207, 210, 218, 210, 0, 0, 309,
  320, 424, 0, 435, 310, 312, 0, 0, 219, 195, 304, 0, 303, 328, 298, 0, 0, 198, 205, 215, 0, 202,
  0, 219, 200, 303, 0, 317, 422, 433, 0, 0, 329, 323, 209, 0, 214, 417, 401, 0, 0, 492, 514, 309,
  0, 297, 431, 418, 0, 0, 201, 201, 305, 0, 315, 0, 208, 204, 212, 0, 210, 304, 323, 0, 0, 331,
  303, 435, 0, 446, 431, 413, 0, 0, 497, 528, 317, 0, 303, 426, 399, 0, 0, 312, 324, 207, 0, 212,
  423, 414, 0, 0, 302, 320, 591, 0, 585, 510, 549, 0, 0, 421, 427, 504, 0, 505, 424, 411, 0, 0,
  530, 515, 294, 0, 326, 429, 410, 0, 0, 314, 327, 397, 0, 424, 318, 301, 0, 0, 213, 206, 325, 0,
  318, 210, 209, 0, 0, 216, 208, 400, 411, 0, 0, 305, 303, 201, 0, 219, 302, 304, 0, 0, 510, 517,
  440, 0, 425, 419, 423, 0, 0, 317, 310, 338, 0, 301, 202, 201, 0, 0, 419, 415, 301, 0, 293, 233,
  197, 0, 205, 0, 214, 316, 302, 0, 297, 0, 301, 203, 215, 0, 0, 210, 211, 431, 411, 0, 0, 297,
  318, 408, 0, 401, 510, 503, 0, 0, 304, 317, 393, 0, 407, 289, 310, 0, 0, 222, 213, 445, 0, 418,
  316, 295, 0, 0, 203, 211, 303, 0, 306, 201, 244, 0, 0, 293, 327, 212, 211, 0]

theorem paths_eq : openPaths subDepth (top 407) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 407) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 72 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 77 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 82 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 85 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 86 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 120 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 123 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 124 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 128 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 132 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 133 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 138 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 140 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 141 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 142 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 145 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 146 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 147 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 149 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 150 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 151 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 154 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 155 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 156 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 159 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 160 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 164 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 167 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 169 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 174 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 177 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 182 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 184 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 188 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 192 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 196 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 197 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 198 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 200 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 201 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 215 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 218 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 222 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 226 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 235 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 237 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 238 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 242 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 245 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 246 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 250 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 252 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 255 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 261 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 263 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 265 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 270 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 273 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 278 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 407) :=
  covered_of_runs (top_valid 407) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part407
