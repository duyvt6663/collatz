import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 442 of 530 (188 runs). -/

namespace Collatz.Floor40.Part442

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 52, 116, 12, 28,
  92, 60, 2, 66, 98, 18, 82, 26, 58, 122, 38, 86, 54, 118, 1, 65, 33, 97, 17, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 21, 85, 53, 117, 77, 45, 109, 3, 67, 35, 99, 19, 83, 51, 115,
  11, 75, 43, 107, 27, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  221, 203, 0, 208, 0, 206, 301, 299, 0, 0, 403, 420, 324, 0, 317, 207, 210, 0, 0, 295, 320, 408,
  0, 406, 308, 320, 0, 0, 417, 436, 521, 0, 499, 317, 319, 0, 0, 404, 421, 292, 0, 311, 205, 202,
  0, 0, 308, 297, 233, 0, 215, 402, 471, 0, 0, 317, 293, 197, 0, 197, 0, 214, 210, 307, 0, 314,
  212, 218, 0, 0, 323, 309, 209, 0, 211, 209, 217, 0, 435, 0, 411, 316, 322, 0, 303, 0, 296, 215,
  201, 0, 0, 339, 298, 205, 0, 212, 0, 200, 200, 321, 0, 325, 229, 0, 211, 223, 0, 217, 306, 351,
  0, 0, 205, 219, 0, 319, 297, 207, 0, 209, 400, 462, 0, 0, 305, 297, 262, 0, 202, 0, 219, 206,
  309, 0, 312, 220, 213, 0, 0, 308, 306, 306, 0, 320, 397, 419, 0, 0, 416, 393, 318, 0, 301, 401,
  415, 0, 0, 518, 516, 306, 0, 306, 245, 207, 0, 0, 203, 206, 309, 331, 0, 0, 203, 200, 404, 0,
  432, 330, 312, 0, 194, 0, 206, 321, 297, 0, 0, 204, 214, 315, 313, 0, 0, 429, 425, 301, 0, 305,
  213, 202, 0, 0, 417, 394, 529, 0, 529, 309, 310, 0, 0, 424, 436, 402, 0, 422, 316, 312, 0, 0,
  402, 405, 506, 0, 490, 592, 623, 0, 0, 500, 495, 409, 0, 430, 516, 503, 0, 194, 0, 213, 316, 322,
  0, 0, 215, 213, 346, 0, 327, 416, 431, 0, 0, 312, 310, 196, 0, 210, 292, 306, 0, 0, 444, 419,
  544, 0, 497, 395, 422, 0, 0, 411, 414, 334, 0, 303, 220, 213, 0, 0, 295, 312]

theorem paths_eq : openPaths subDepth (top 442) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 442) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 32 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 33 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 37 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 46 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 48 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 86 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 93 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 117 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 121 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 145 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 148 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 149 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 152 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 154 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 157 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 158 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 159 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 162 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 167 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 169 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 174 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 176 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 178 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 183 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 187 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 190 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 194 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 197 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 202 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 203 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 204 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 206 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 207 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 211 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 212 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 213 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 215 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 217 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 221 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 222 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 224 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 225 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 226 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 229 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 230 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 231 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 233 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 234 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 235 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 239 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 241 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 246 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 249 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 250 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 254 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 258 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 262 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 263 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 264 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 266 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 267 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 280 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 442) :=
  covered_of_runs (top_valid 442) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part442
