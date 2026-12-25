import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 374 of 530 (188 runs). -/

namespace Collatz.Floor40.Part374

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 8, 72, 40, 104, 24, 88, 120, 4, 68, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92, 60,
  124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 9, 73, 41, 121, 37, 101, 21, 85, 53, 13, 77, 109, 3, 67,
  35, 99, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 103, 23, 87, 55, 119, 15, 47, 111,
  95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  301, 314, 0, 0, 199, 220, 191, 0, 213, 390, 0, 401, 307, 298, 0, 0, 206, 200, 299, 0, 327, 214,
  201, 0, 0, 331, 338, 212, 211, 0, 0, 216, 210, 298, 0, 299, 0, 223, 214, 209, 0, 203, 312, 310,
  0, 0, 353, 314, 401, 0, 402, 418, 444, 0, 0, 517, 509, 321, 0, 305, 411, 407, 0, 0, 303, 313,
  205, 0, 213, 434, 403, 0, 0, 311, 302, 512, 0, 500, 439, 407, 0, 0, 413, 444, 351, 0, 327, 204,
  225, 0, 0, 323, 300, 296, 0, 323, 416, 400, 0, 0, 296, 356, 213, 0, 205, 430, 435, 0, 0, 336,
  316, 210, 0, 202, 0, 216, 219, 312, 0, 311, 317, 332, 0, 0, 421, 409, 524, 0, 484, 445, 435, 0,
  0, 459, 393, 309, 0, 309, 217, 202, 0, 0, 307, 302, 409, 0, 422, 526, 495, 0, 0, 520, 519, 595,
  0, 588, 321, 297, 0, 0, 419, 404, 530, 0, 540, 418, 409, 0, 305, 318, 0, 0, 203, 212, 208, 0,
  209, 0, 208, 208, 0, 312, 289, 205, 0, 215, 313, 307, 0, 0, 429, 400, 312, 0, 298, 0, 215, 210,
  330, 0, 315, 0, 199, 208, 234, 206, 0, 0, 312, 331, 323, 0, 298, 432, 417, 0, 198, 0, 202, 315,
  317, 0, 0, 212, 209, 302, 0, 319, 198, 207, 0, 0, 424, 407, 299, 0, 301, 305, 305, 0, 0, 413,
  446, 511, 0, 507, 418, 416, 0, 0, 233, 200, 306, 0, 310, 0, 201, 228, 245, 0, 214, 303, 365, 0,
  0, 307, 304, 400, 0, 418, 205, 218, 0, 205, 0, 222, 312, 306, 0, 224, 0, 203]

theorem paths_eq : openPaths subDepth (top 374) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 374) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 55 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 56 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 57 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 60 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 61 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 65 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 78 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 79 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 82 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 83 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 86 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 91 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 93 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 96 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 97 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 105 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 106 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 110 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 115 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 119 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 125 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 126 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 128 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 129 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 130 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 133 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 134 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 137 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 142 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 144 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 146 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 147 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 148 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 151 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 152 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 153 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 155 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 156 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 160 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 161 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 164 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 165 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 174 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 182 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 186 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 190 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 191 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 198 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 205 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 218 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 220 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 225 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 228 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 232 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 236 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 238 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 242 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 243 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 245 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 246 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 247 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 251 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 254 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 258 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 262 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 266 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 269 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 271 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 279 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 374) :=
  covered_of_runs (top_valid 374) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part374
