import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 9 of 530 (188 runs). -/

namespace Collatz.Floor40.Part009

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 80, 48, 40, 104, 24, 88, 120, 12, 76, 108, 60, 34, 82, 50, 114, 10, 74, 42, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 93, 61, 125, 3,
  67, 99, 11, 75, 43, 107, 27, 91, 59, 7, 71, 39, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  320, 315, 0, 0, 197, 207, 208, 0, 202, 207, 201, 0, 0, 318, 333, 404, 0, 437, 313, 311, 0, 304,
  0, 326, 208, 0, 236, 303, 309, 0, 216, 0, 221, 212, 0, 206, 202, 216, 0, 209, 201, 0, 0, 307,
  301, 198, 0, 201, 302, 316, 0, 0, 219, 218, 221, 0, 218, 0, 310, 319, 205, 0, 218, 422, 420, 0,
  0, 295, 307, 291, 0, 297, 219, 203, 0, 0, 426, 416, 310, 0, 311, 219, 207, 0, 207, 0, 219, 297,
  291, 0, 0, 206, 207, 315, 0, 305, 303, 307, 0, 0, 425, 410, 421, 0, 402, 309, 329, 0, 0, 424,
  435, 499, 0, 525, 538, 532, 0, 0, 413, 431, 399, 0, 404, 309, 304, 0, 0, 486, 491, 417, 0, 415,
  586, 599, 0, 0, 507, 497, 399, 0, 412, 294, 296, 0, 0, 411, 410, 491, 0, 499, 302, 324, 0, 0,
  414, 393, 319, 0, 310, 211, 208, 0, 0, 402, 429, 516, 0, 510, 318, 300, 0, 0, 416, 421, 345, 0,
  300, 212, 218, 0, 0, 397, 413, 321, 0, 304, 222, 201, 0, 0, 327, 298, 300, 0, 305, 411, 414, 0,
  250, 0, 193, 298, 334, 0, 0, 204, 207, 212, 0, 200, 321, 299, 0, 207, 0, 196, 0, 310, 325, 437,
  0, 410, 319, 313, 0, 0, 219, 201, 347, 0, 312, 226, 205, 0, 0, 224, 198, 306, 328, 0, 0, 206,
  205, 218, 0, 199, 0, 299, 303, 209, 0, 199, 412, 412, 0, 0, 312, 310, 504, 0, 491, 402, 418, 0,
  0, 417, 428, 319, 0, 312, 206, 208, 0, 0, 302, 313, 314, 0, 302, 421, 404, 0]

theorem paths_eq : openPaths subDepth (top 9) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 9) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 77 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 80 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 84 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 88 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 96 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 100 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 101 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 102 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 106 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 120 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 122 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 124 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 128 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 129 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 131 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 132 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 133 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 136 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 137 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 138 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 140 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 142 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 146 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 147 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 149 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 150 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 154 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 155 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 158 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 163 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 164 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 165 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 167 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 168 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 172 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 173 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 176 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 181 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 182 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 185 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 190 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 192 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 195 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 207 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 211 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 217 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 219 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 223 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 228 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 231 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 236 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 243 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 248 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 252 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 253 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 257 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 258 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 260 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 261 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 262 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 265 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 280 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 9) :=
  covered_of_runs (top_valid 9) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part009
