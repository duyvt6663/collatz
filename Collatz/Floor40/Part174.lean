import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 174 of 530 (188 runs). -/

namespace Collatz.Floor40.Part174

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 48, 112, 8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 12, 76, 44, 108, 28, 92,
  60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 105, 25, 57, 121, 5, 69, 37, 21, 85, 93, 61, 125, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 79, 31,
  95, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  214, 0, 207, 0, 203, 217, 307, 0, 305, 216, 203, 0, 0, 310, 318, 207, 213, 0, 0, 195, 221, 298,
  0, 311, 304, 308, 0, 0, 416, 437, 214, 0, 203, 300, 323, 0, 0, 294, 306, 409, 0, 417, 0, 206,
  204, 342, 0, 312, 205, 204, 0, 0, 315, 292, 201, 0, 211, 420, 446, 0, 0, 314, 313, 298, 0, 312,
  397, 416, 0, 0, 529, 503, 409, 0, 411, 201, 207, 0, 0, 302, 291, 301, 0, 310, 404, 408, 0, 0,
  426, 444, 325, 0, 314, 443, 421, 0, 0, 528, 499, 207, 0, 195, 0, 225, 214, 303, 0, 354, 412, 420,
  0, 0, 303, 300, 205, 0, 202, 307, 304, 0, 0, 441, 403, 315, 0, 309, 202, 205, 0, 0, 320, 309,
  483, 0, 493, 388, 426, 0, 0, 404, 406, 315, 0, 308, 351, 314, 0, 0, 426, 413, 499, 0, 504, 421,
  424, 0, 0, 504, 515, 598, 0, 669, 516, 513, 0, 0, 408, 413, 0, 230, 218, 205, 0, 204, 0, 200,
  221, 299, 0, 304, 311, 303, 0, 0, 436, 407, 305, 0, 310, 0, 323, 322, 210, 0, 232, 0, 214, 208,
  321, 0, 296, 211, 210, 0, 211, 0, 204, 297, 320, 0, 0, 212, 195, 302, 0, 312, 426, 424, 0, 0,
  303, 306, 205, 0, 222, 304, 303, 0, 0, 418, 429, 547, 0, 523, 434, 441, 0, 0, 420, 413, 326, 0,
  297, 200, 220, 0, 0, 294, 308, 199, 0, 224, 319, 317, 0, 0, 305, 309, 424, 0, 408, 0, 205, 204,
  310, 0, 310, 203, 215, 0, 202, 0, 205, 242, 0, 206, 310, 326, 0, 209, 0, 202]

theorem paths_eq : openPaths subDepth (top 174) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 174) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 57 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 62 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 65 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 85 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 88 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 89 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 92 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 94 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 97 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 98 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 105 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 108 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 109 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 113 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 117 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 122 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 125 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 130 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 132 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 134 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 135 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 136 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 139 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 140 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 143 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 145 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 149 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 150 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 152 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 153 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 154 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 157 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 158 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 159 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 161 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 166 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 170 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 181 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 185 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 191 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 204 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 213 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 216 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 217 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 225 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 231 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 234 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 235 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 238 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 239 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 247 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 249 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 260 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 263 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 266 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 270 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 174) :=
  covered_of_runs (top_valid 174) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part174
