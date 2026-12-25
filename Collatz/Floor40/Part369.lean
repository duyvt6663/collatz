import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 369 of 530 (188 runs). -/

namespace Collatz.Floor40.Part369

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 8, 40, 104, 56, 120, 76, 28, 92, 124, 2, 66, 98, 50, 10, 74, 42, 106, 26, 90, 58, 6,
  70, 38, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73,
  41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 29, 93, 61, 125, 19, 83,
  115, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  210, 202, 0, 0, 321, 300, 229, 0, 203, 0, 316, 308, 397, 402, 0, 0, 312, 309, 0, 205, 214, 310,
  0, 326, 204, 204, 0, 209, 218, 0, 0, 304, 316, 202, 230, 0, 0, 201, 229, 302, 0, 296, 0, 196,
  217, 0, 216, 206, 339, 299, 0, 0, 426, 416, 306, 0, 328, 215, 209, 0, 0, 300, 303, 206, 0, 215,
  226, 203, 0, 311, 0, 311, 203, 205, 0, 0, 200, 210, 313, 298, 0, 0, 200, 212, 401, 0, 417, 310,
  311, 0, 0, 494, 483, 411, 0, 434, 413, 421, 0, 0, 306, 313, 220, 0, 218, 318, 318, 0, 0, 314,
  325, 416, 0, 440, 512, 512, 0, 0, 599, 610, 502, 0, 515, 402, 437, 0, 0, 490, 500, 407, 0, 421,
  418, 433, 0, 0, 310, 293, 200, 0, 206, 321, 318, 0, 0, 303, 334, 433, 0, 422, 425, 429, 0, 0,
  300, 314, 439, 0, 410, 493, 515, 0, 0, 317, 310, 437, 0, 396, 304, 303, 0, 0, 205, 198, 498, 0,
  409, 524, 530, 0, 0, 315, 310, 419, 0, 416, 209, 201, 0, 0, 305, 308, 213, 203, 0, 0, 198, 214,
  293, 0, 313, 336, 313, 0, 0, 412, 425, 216, 199, 0, 0, 313, 287, 206, 195, 0, 194, 0, 221, 315,
  328, 0, 0, 201, 198, 308, 0, 303, 416, 422, 0, 0, 323, 315, 204, 0, 207, 304, 322, 0, 0, 413,
  420, 291, 0, 331, 218, 206, 0, 0, 298, 296, 223, 0, 224, 211, 201, 0, 419, 0, 407, 301, 302, 0,
  0, 198, 206, 328, 0, 317, 499, 515, 0, 0, 403, 412, 401, 0, 402, 312, 322, 0]

theorem paths_eq : openPaths subDepth (top 369) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 369) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 37 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 41 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 46 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 49 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 53 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 56 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 61 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 63 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 67 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 71 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 76 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 79 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 84 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 86 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 88 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 91 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 92 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 95 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 96 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 97 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 101 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 105 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 109 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 111 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 120 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 123 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 124 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 127 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 128 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 129 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 131 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 132 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 133 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 137 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 141 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 145 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 147 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 149 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 150 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 151 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 155 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 158 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 159 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 160 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 163 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 165 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 167 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 169 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 174 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 176 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 177 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 178 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 181 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 183 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 185 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 196 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 200 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 202 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 206 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 213 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 218 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 220 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 225 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 228 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 233 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 237 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 241 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 245 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 250 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 252 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 256 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 260 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 262 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 267 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 270 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 271 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 274 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 280 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 369) :=
  covered_of_runs (top_valid 369) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part369
