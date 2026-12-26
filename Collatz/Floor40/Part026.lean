import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 26 of 530 (188 runs). -/

namespace Collatz.Floor40.Part026

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 8, 72, 104, 24, 88, 44, 92, 60, 124, 66, 34, 98, 18, 10, 74, 42, 106, 26, 58, 122, 6,
  38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 77, 45, 109, 29, 93, 61, 125, 83,
  51, 115, 11, 75, 43, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  298, 0, 295, 204, 220, 0, 0, 206, 219, 0, 417, 419, 302, 0, 311, 0, 314, 304, 210, 0, 202, 319,
  292, 0, 0, 222, 209, 0, 204, 212, 310, 0, 320, 207, 199, 0, 210, 0, 205, 297, 306, 0, 0, 210,
  204, 218, 0, 197, 298, 302, 0, 0, 206, 222, 408, 0, 410, 303, 323, 0, 0, 201, 203, 207, 213, 0,
  0, 293, 316, 199, 0, 213, 0, 218, 202, 322, 0, 298, 430, 425, 0, 0, 295, 330, 199, 0, 226, 296,
  303, 0, 0, 419, 404, 319, 0, 302, 418, 435, 0, 0, 493, 494, 306, 0, 300, 407, 401, 0, 0, 316,
  307, 216, 0, 211, 502, 510, 0, 0, 411, 421, 607, 0, 608, 543, 527, 0, 0, 416, 411, 307, 0, 322,
  403, 437, 0, 0, 512, 515, 300, 0, 309, 435, 419, 0, 0, 316, 304, 204, 0, 202, 432, 414, 0, 0,
  511, 502, 311, 0, 307, 429, 404, 0, 0, 298, 330, 213, 0, 216, 404, 406, 0, 0, 336, 323, 323, 0,
  304, 396, 415, 0, 0, 520, 501, 446, 0, 424, 0, 223, 225, 294, 0, 307, 212, 204, 0, 0, 293, 313,
  417, 0, 424, 307, 320, 0, 0, 241, 206, 0, 219, 208, 303, 0, 325, 204, 195, 0, 0, 302, 310, 207,
  0, 211, 220, 203, 0, 298, 0, 315, 215, 197, 0, 0, 422, 399, 306, 0, 307, 296, 318, 0, 0, 200,
  203, 409, 0, 409, 299, 295, 0, 0, 208, 214, 209, 227, 0, 0, 293, 302, 213, 0, 208, 294, 317, 0,
  0, 304, 301, 439, 0, 420, 418, 424, 0, 0, 295, 305, 410, 0, 410, 519, 509, 0]

theorem paths_eq : openPaths subDepth (top 26) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 26) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 68 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 73 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 77 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 79 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 83 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 87 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 91 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 92 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 97 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 100 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 101 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 104 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 106 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 110 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 114 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 115 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 118 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 123 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 124 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 127 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 128 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 131 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 133 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 136 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 138 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 141 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 142 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 146 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 150 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 151 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 154 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 155 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 156 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 159 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 160 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 164 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 168 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 169 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 173 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 176 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 178 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 181 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 182 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 183 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 185 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 188 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 191 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 196 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 198 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 200 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 202 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 208 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 212 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 217 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 219 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 223 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 227 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 232 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 233 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 236 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 238 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 243 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 245 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 247 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 252 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 257 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 261 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 265 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 267 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 269 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 270 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 271 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 275 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 278 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 279 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 280 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 282 := forall_lt_chunk a98 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 26) :=
  covered_of_runs (top_valid 26) paths_eq (by decide) (by decide)
    (fun i hi => a99 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part026
