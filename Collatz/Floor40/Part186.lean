import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 186 of 530 (188 runs). -/

namespace Collatz.Floor40.Part186

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 124, 2, 34, 98, 10, 74, 42, 106, 90, 58, 122, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 65, 17, 81, 113, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37,
  101, 21, 85, 53, 13, 77, 45, 109, 29, 93, 61, 125, 11, 43, 107, 91, 7, 71, 23, 55, 119, 79, 47,
  111]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  294, 312, 0, 0, 424, 443, 493, 0, 518, 409, 403, 0, 0, 490, 497, 612, 0, 612, 492, 505, 0, 0,
  445, 416, 498, 0, 517, 429, 398, 0, 0, 418, 397, 300, 0, 325, 200, 205, 0, 0, 310, 317, 305, 0,
  300, 424, 413, 0, 0, 426, 412, 328, 0, 296, 426, 402, 0, 0, 487, 504, 296, 0, 314, 410, 432, 0,
  0, 306, 300, 197, 0, 210, 417, 406, 0, 0, 321, 305, 215, 0, 208, 304, 307, 0, 0, 203, 214, 324,
  0, 327, 0, 214, 216, 204, 0, 199, 0, 210, 200, 320, 0, 314, 0, 212, 210, 302, 0, 339, 361, 314,
  0, 0, 399, 419, 226, 220, 0, 0, 300, 314, 213, 0, 200, 0, 216, 209, 303, 0, 329, 223, 212, 0, 0,
  307, 312, 434, 0, 408, 336, 306, 0, 0, 206, 212, 323, 0, 318, 402, 414, 0, 0, 498, 520, 410, 0,
  403, 417, 409, 0, 0, 329, 295, 202, 0, 201, 328, 301, 0, 225, 0, 205, 212, 0, 215, 317, 310, 0,
  211, 0, 205, 0, 216, 248, 320, 0, 298, 201, 223, 0, 0, 308, 297, 419, 0, 430, 315, 299, 0, 0,
  232, 221, 333, 0, 301, 432, 416, 0, 0, 315, 333, 198, 0, 207, 305, 306, 0, 0, 212, 207, 213, 0,
  210, 0, 404, 399, 313, 0, 305, 198, 207, 0, 0, 336, 313, 511, 0, 495, 413, 419, 0, 0, 415, 426,
  311, 0, 326, 205, 0, 216, 0, 223, 204, 301, 0, 307, 0, 203, 208, 0, 305, 298, 207, 0, 212, 324,
  0, 305, 0, 400, 470, 338, 0, 315, 0, 214, 208, 317, 0, 309, 205, 205, 0]

theorem paths_eq : openPaths subDepth (top 186) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 186) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 6 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 8 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 9 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 10 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 13 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 14 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 15 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 17 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 18 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 19 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 22 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 23 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 24 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 26 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 27 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 28 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 31 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 32 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 35 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 40 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 42 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 45 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 46 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 49 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 50 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 53 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 55 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 58 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 59 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 62 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 64 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 68 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 72 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 73 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 77 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 81 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 85 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 89 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 93 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 98 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 101 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 105 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 108 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 112 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 113 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 115 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 119 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 124 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 128 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 133 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 135 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 137 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 139 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 144 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 147 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 148 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 151 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 152 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 153 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 155 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 156 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 157 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 161 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 165 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 168 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 181 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 185 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 190 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 196 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 201 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 204 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 205 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 209 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 213 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 217 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 221 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 224 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 227 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 232 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 234 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 236 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 237 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 238 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 241 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 245 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 254 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 261 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 270 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 274 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 278 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 186) :=
  covered_of_runs (top_valid 186) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part186
