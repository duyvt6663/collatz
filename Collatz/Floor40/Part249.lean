import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 249 of 530 (188 runs). -/

namespace Collatz.Floor40.Part249

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 56, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 28, 92,
  60, 124, 2, 34, 98, 82, 70, 38, 102, 14, 46, 110, 62, 126, 1, 65, 33, 97, 81, 49, 113, 25, 89,
  121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 3, 67, 35, 99, 19, 83, 115,
  11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  206, 0, 206, 322, 299, 0, 0, 213, 217, 321, 0, 316, 403, 418, 0, 0, 334, 320, 213, 0, 223, 201,
  213, 0, 0, 311, 303, 205, 204, 0, 199, 220, 0, 410, 0, 418, 316, 304, 0, 0, 194, 204, 305, 0,
  309, 501, 499, 0, 0, 444, 399, 436, 0, 413, 295, 307, 0, 0, 313, 317, 204, 0, 201, 202, 201, 0,
  297, 0, 320, 198, 201, 0, 0, 419, 412, 330, 0, 307, 216, 225, 0, 201, 0, 228, 312, 308, 0, 199,
  0, 205, 214, 0, 202, 304, 314, 0, 0, 214, 193, 308, 322, 0, 416, 0, 418, 320, 316, 0, 211, 209,
  0, 0, 304, 338, 204, 0, 212, 305, 306, 0, 0, 326, 308, 400, 0, 402, 0, 198, 212, 299, 0, 297,
  206, 225, 0, 217, 0, 215, 310, 320, 0, 203, 0, 202, 308, 305, 0, 0, 413, 435, 535, 0, 522, 421,
  412, 0, 0, 415, 411, 299, 0, 324, 208, 219, 0, 0, 318, 311, 305, 0, 306, 412, 396, 0, 0, 328,
  317, 195, 0, 203, 324, 305, 0, 0, 205, 211, 221, 0, 210, 0, 424, 419, 312, 0, 296, 213, 211, 0,
  0, 306, 297, 207, 0, 219, 329, 322, 0, 212, 0, 226, 309, 307, 0, 0, 418, 404, 311, 0, 336, 228,
  211, 0, 0, 414, 402, 508, 0, 504, 311, 306, 0, 0, 413, 432, 482, 0, 507, 600, 591, 0, 0, 505,
  488, 389, 0, 437, 544, 514, 0, 0, 407, 419, 421, 0, 411, 307, 314, 0, 0, 203, 212, 311, 0, 316,
  296, 317, 0, 0, 403, 394, 417, 0, 413, 309, 306, 0, 0, 417, 405, 504, 0, 508]

theorem paths_eq : openPaths subDepth (top 249) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 249) paths groups i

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
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 49 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 53 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 118 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 131 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 148 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 149 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 150 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 152 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 153 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 154 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 157 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 158 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 161 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 166 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 168 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 172 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 176 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 180 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 184 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 188 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 191 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 194 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 199 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 201 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 205 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 210 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 214 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 215 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 218 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 223 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 224 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 225 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 227 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 228 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 232 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 233 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 234 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 236 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 237 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 238 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 241 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 242 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 243 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 245 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 246 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 247 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 250 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 251 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 252 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 254 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 256 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 261 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 264 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 268 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 270 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 272 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 274 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 278 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 279 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 281 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 249) :=
  covered_of_runs (top_valid 249) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part249
