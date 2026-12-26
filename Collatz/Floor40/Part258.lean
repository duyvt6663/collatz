import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 258 of 530 (184 runs). -/

namespace Collatz.Floor40.Part258

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 8, 72, 40, 104, 24, 56, 120, 2, 66, 98, 50, 10, 74, 42, 106, 26, 90, 58, 6, 70, 38,
  22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 29, 93, 61, 125, 19, 83, 115,
  75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  208, 0, 216, 314, 326, 0, 0, 211, 202, 305, 321, 0, 0, 201, 209, 415, 0, 413, 309, 310, 0, 0,
  214, 208, 206, 214, 0, 0, 308, 333, 196, 215, 0, 0, 330, 310, 210, 216, 0, 214, 195, 0, 339, 0,
  303, 429, 412, 0, 0, 322, 311, 203, 0, 204, 313, 324, 0, 0, 208, 196, 194, 0, 213, 0, 306, 328,
  206, 0, 196, 206, 201, 0, 332, 0, 322, 206, 209, 0, 0, 404, 400, 299, 0, 310, 503, 490, 0, 0,
  434, 445, 413, 0, 420, 292, 308, 0, 0, 211, 217, 318, 0, 325, 305, 312, 0, 0, 442, 406, 491, 0,
  510, 594, 622, 0, 0, 522, 500, 413, 0, 419, 519, 483, 0, 0, 408, 414, 463, 0, 415, 320, 302, 0,
  0, 195, 199, 300, 0, 315, 295, 304, 0, 0, 394, 429, 423, 0, 410, 296, 302, 0, 0, 417, 427, 516,
  0, 489, 339, 325, 0, 0, 407, 398, 319, 0, 298, 219, 202, 0, 0, 411, 423, 526, 0, 493, 326, 317,
  0, 0, 411, 420, 200, 0, 201, 299, 317, 0, 203, 0, 199, 226, 212, 0, 0, 303, 309, 300, 0, 315,
  412, 404, 0, 232, 0, 205, 306, 320, 0, 205, 0, 217, 0, 220, 214, 332, 0, 308, 217, 208, 0, 0,
  297, 311, 420, 0, 413, 332, 336, 0, 0, 216, 205, 308, 0, 314, 419, 401, 0, 0, 319, 323, 202, 0,
  225, 298, 329, 0, 0, 211, 195, 196, 0, 207, 0, 423, 397, 317, 0, 310, 193, 212, 0, 0, 311, 311,
  517, 0, 501, 424, 402, 0, 0, 429, 414, 310, 0, 299]

theorem paths_eq : openPaths subDepth (top 258) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 258) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 74 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 79 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 84 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 85 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 88 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 89 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 108 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 110 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 111 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 112 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 115 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 116 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 117 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 119 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 120 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 121 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 124 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 125 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 126 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 128 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 130 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 135 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 138 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 142 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 143 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 144 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 146 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 148 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 152 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 153 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 155 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 156 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 160 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 161 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 164 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 169 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 170 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 171 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 173 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 174 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 178 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 179 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 182 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 184 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 189 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 197 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 199 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 203 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 205 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 211 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 215 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 220 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 222 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 224 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 226 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 231 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 234 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 235 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 239 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 243 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 247 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 251 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 254 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 257 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 262 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 264 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 268 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 271 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 272 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 275 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 276 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 258) :=
  covered_of_runs (top_valid 258) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part258
