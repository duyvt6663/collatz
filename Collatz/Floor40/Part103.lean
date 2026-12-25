import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 103 of 530 (188 runs). -/

namespace Collatz.Floor40.Part103

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 116, 28, 60,
  124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 33, 97, 17, 81, 49, 9, 73, 105, 5, 69, 37, 117, 3, 67, 99,
  19, 83, 51, 115, 11, 43, 107, 91, 7, 71, 39, 103, 23, 87, 55, 119, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 199, 230, 309, 0, 302, 0, 208, 214, 208, 0, 202, 306, 289, 0, 0, 304, 324, 416, 0, 465, 410,
  400, 0, 0, 505, 510, 298, 0, 295, 400, 400, 0, 0, 299, 297, 234, 0, 224, 420, 396, 0, 0, 319,
  317, 441, 0, 408, 319, 300, 0, 0, 205, 203, 310, 0, 303, 213, 207, 0, 0, 314, 302, 209, 209, 0,
  199, 0, 201, 0, 213, 213, 301, 0, 292, 314, 293, 0, 0, 410, 414, 483, 0, 506, 423, 405, 0, 0,
  401, 445, 318, 0, 293, 207, 207, 0, 0, 310, 291, 435, 0, 399, 533, 521, 0, 0, 508, 488, 603, 0,
  586, 308, 310, 0, 0, 414, 405, 516, 0, 523, 421, 402, 0, 0, 309, 304, 201, 0, 224, 421, 411, 0,
  0, 297, 305, 217, 0, 204, 0, 203, 222, 305, 0, 301, 209, 214, 0, 0, 319, 327, 307, 0, 288, 417,
  401, 0, 0, 401, 436, 313, 0, 308, 399, 450, 0, 0, 518, 507, 0, 324, 317, 201, 0, 216, 323, 299,
  0, 0, 415, 417, 325, 0, 314, 0, 201, 209, 294, 0, 330, 0, 202, 229, 308, 303, 0, 0, 208, 200,
  197, 0, 203, 0, 198, 213, 0, 218, 226, 345, 0, 315, 0, 217, 214, 205, 0, 196, 293, 306, 0, 0,
  306, 301, 417, 0, 404, 194, 215, 0, 225, 0, 197, 320, 313, 0, 228, 0, 212, 307, 0, 308, 200, 213,
  0, 0, 417, 418, 300, 0, 297, 307, 316, 0, 0, 418, 426, 501, 0, 504, 396, 408, 0, 205, 0, 197,
  319, 304, 0, 0, 228, 205, 316, 0, 307, 411, 411, 0, 0, 311, 321, 196, 0, 215]

theorem paths_eq : openPaths subDepth (top 103) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 103) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 26 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 27 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 30 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 34 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 36 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 49 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 84 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 85 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 88 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 89 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 92 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 97 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 99 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 102 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 103 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 106 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 107 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 108 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 110 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 111 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 115 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 116 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 117 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 119 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 120 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 121 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 129 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 130 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 134 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 139 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 143 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 148 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 150 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 153 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 154 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 157 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 158 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 161 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 163 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 166 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 171 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 182 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 186 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 190 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 193 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 203 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 207 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 211 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 215 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 220 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 222 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 224 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 226 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 231 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 234 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 239 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 244 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 245 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 248 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 250 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 254 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 255 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 257 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 258 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 259 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 263 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 265 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 270 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 273 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 103) :=
  covered_of_runs (top_valid 103) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part103
