import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 126 of 530 (188 runs). -/

namespace Collatz.Floor40.Part126

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 68, 20, 84, 116, 76, 44, 108, 28, 92,
  60, 124, 82, 50, 114, 10, 74, 26, 58, 122, 14, 46, 110, 94, 1, 65, 33, 97, 17, 81, 49, 113, 73,
  41, 105, 25, 89, 57, 121, 5, 37, 101, 13, 77, 45, 109, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51,
  115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  297, 311, 0, 0, 404, 430, 516, 0, 520, 411, 404, 0, 0, 426, 403, 316, 0, 320, 223, 202, 0, 0,
  301, 315, 311, 0, 316, 409, 430, 0, 0, 331, 310, 218, 0, 213, 326, 322, 0, 0, 227, 219, 208, 0,
  221, 203, 0, 195, 215, 0, 210, 339, 321, 0, 209, 0, 205, 0, 211, 211, 330, 0, 309, 208, 215, 0,
  0, 321, 302, 406, 0, 418, 305, 318, 0, 0, 215, 227, 0, 210, 208, 300, 0, 305, 252, 222, 0, 0,
  308, 310, 224, 0, 211, 304, 0, 301, 0, 405, 414, 306, 0, 297, 202, 0, 225, 0, 206, 232, 308, 0,
  311, 0, 209, 206, 0, 305, 300, 219, 0, 198, 411, 397, 0, 0, 296, 301, 319, 0, 322, 417, 427, 0,
  0, 523, 497, 419, 0, 434, 0, 223, 204, 308, 0, 302, 251, 218, 0, 0, 334, 304, 414, 0, 406, 300,
  335, 0, 0, 237, 196, 217, 0, 205, 0, 220, 216, 294, 0, 322, 0, 213, 237, 328, 0, 315, 319, 312,
  0, 0, 411, 413, 249, 208, 0, 0, 344, 299, 213, 0, 211, 310, 301, 0, 0, 408, 422, 512, 0, 553,
  425, 426, 0, 0, 539, 549, 599, 0, 598, 526, 513, 0, 0, 403, 464, 513, 0, 506, 399, 392, 0, 0,
  447, 402, 306, 0, 327, 204, 218, 0, 0, 308, 311, 303, 0, 288, 412, 399, 0, 0, 425, 415, 300, 0,
  321, 411, 441, 0, 0, 494, 493, 298, 0, 305, 410, 419, 0, 0, 303, 305, 204, 0, 206, 425, 402, 0,
  0, 309, 302, 215, 0, 236, 307, 304, 0, 0, 211, 223, 328, 0, 313, 0, 219, 207]

theorem paths_eq : openPaths subDepth (top 126) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 126) paths groups i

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
theorem a9 : A 17 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 24 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 27 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 28 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 32 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 36 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 40 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 44 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 48 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 69 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 90 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 117 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 121 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 133 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 134 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 135 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 140 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 143 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 148 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 150 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 152 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 154 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 159 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 164 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 167 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 174 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 178 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 179 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 181 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 185 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 189 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 193 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 194 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 195 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 197 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 198 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 199 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 202 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 203 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 204 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 206 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 207 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 208 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 211 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 212 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 213 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 215 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 216 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 220 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 221 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 224 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 229 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 231 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 234 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 235 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 239 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 242 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 244 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 247 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 248 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 251 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 253 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 261 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 126) :=
  covered_of_runs (top_valid 126) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part126
