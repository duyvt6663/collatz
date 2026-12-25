import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 395 of 530 (188 runs). -/

namespace Collatz.Floor40.Part395

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 112, 8, 72, 40, 104, 24, 88, 120, 4, 68, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28,
  92, 60, 124, 10, 26, 90, 58, 70, 38, 102, 54, 118, 30, 94, 126, 17, 81, 49, 9, 41, 105, 25, 89,
  57, 121, 5, 69, 37, 101, 21, 85, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  313, 298, 0, 0, 202, 220, 204, 0, 228, 0, 208, 200, 394, 0, 416, 312, 315, 0, 0, 229, 198, 298,
  0, 319, 198, 203, 0, 0, 314, 309, 249, 214, 0, 0, 221, 204, 306, 0, 320, 0, 225, 215, 204, 0,
  233, 300, 319, 0, 0, 307, 309, 443, 0, 405, 416, 418, 0, 0, 510, 499, 303, 0, 317, 404, 440, 0,
  0, 328, 315, 216, 0, 205, 399, 409, 0, 0, 307, 297, 0, 194, 201, 303, 0, 345, 195, 202, 0, 0,
  202, 206, 0, 311, 327, 331, 0, 316, 408, 434, 0, 304, 312, 0, 0, 201, 215, 238, 204, 0, 0, 324,
  306, 209, 230, 0, 309, 0, 301, 211, 204, 0, 0, 210, 224, 247, 213, 0, 231, 0, 208, 331, 325, 0,
  0, 414, 418, 306, 0, 296, 212, 211, 0, 0, 294, 310, 430, 0, 424, 323, 318, 0, 0, 208, 218, 317,
  0, 304, 209, 248, 0, 0, 325, 308, 209, 208, 0, 0, 338, 295, 424, 0, 415, 289, 310, 0, 0, 241,
  210, 416, 0, 440, 482, 508, 0, 0, 319, 324, 406, 0, 422, 454, 410, 0, 0, 327, 301, 209, 0, 202,
  293, 336, 0, 0, 547, 521, 435, 0, 402, 408, 403, 0, 0, 302, 330, 312, 0, 337, 230, 205, 0, 0,
  207, 206, 307, 307, 0, 0, 218, 202, 412, 0, 428, 305, 323, 0, 0, 295, 304, 225, 0, 195, 413, 405,
  0, 0, 294, 319, 315, 0, 316, 403, 415, 0, 0, 497, 496, 410, 0, 401, 426, 397, 0, 0, 505, 489,
  314, 0, 304, 437, 438, 0, 0, 410, 425, 503, 0, 494, 522, 516, 0, 0, 583, 624]

theorem paths_eq : openPaths subDepth (top 395) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 395) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 42 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 55 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 58 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 59 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 60 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 63 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 64 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 72 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 117 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 126 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 137 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 142 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 146 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 148 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 153 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 156 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 161 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 166 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 168 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 170 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 172 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 177 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 179 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 180 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 181 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 184 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 186 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 188 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 189 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 190 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 194 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 198 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 202 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 203 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 204 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 206 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 207 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 208 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 212 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 215 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 220 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 223 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 228 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 230 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 232 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 236 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 240 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 241 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 245 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 248 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 250 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 253 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 254 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 255 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 257 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 258 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 259 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 262 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 263 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 264 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 267 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 268 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 271 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 272 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 273 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 275 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 276 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 277 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 280 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 281 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 395) :=
  covered_of_runs (top_valid 395) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part395
