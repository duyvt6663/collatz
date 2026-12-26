import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 485 of 530 (184 runs). -/

namespace Collatz.Floor40.Part485

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 92, 60, 124, 2, 66, 98, 10, 74, 42, 106, 26, 90, 58, 6, 70, 38, 22, 86, 54, 118,
  14, 78, 46, 110, 30, 94, 62, 126, 33, 81, 49, 113, 9, 73, 41, 25, 89, 57, 121, 5, 69, 37, 101,
  21, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 7, 39, 103, 23, 87, 55, 119, 15, 79, 47]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  510, 0, 494, 411, 452, 0, 0, 410, 419, 302, 0, 297, 524, 520, 0, 0, 442, 411, 602, 0, 601, 519,
  491, 0, 0, 404, 416, 301, 0, 296, 419, 419, 0, 0, 513, 510, 310, 0, 301, 404, 421, 0, 0, 337,
  292, 214, 0, 198, 388, 395, 0, 0, 533, 512, 322, 0, 297, 402, 392, 0, 0, 322, 310, 204, 0, 203,
  422, 435, 0, 0, 294, 313, 211, 0, 198, 311, 317, 0, 0, 318, 333, 405, 0, 412, 0, 211, 196, 314,
  0, 324, 224, 211, 0, 0, 203, 203, 290, 0, 313, 0, 206, 199, 328, 315, 0, 0, 399, 478, 308, 0,
  303, 208, 216, 0, 0, 302, 301, 222, 0, 214, 211, 203, 0, 308, 0, 321, 222, 234, 0, 0, 206, 193,
  296, 317, 0, 0, 228, 202, 433, 0, 410, 316, 324, 0, 0, 517, 504, 410, 0, 401, 393, 422, 0, 0,
  295, 303, 214, 0, 201, 312, 315, 0, 0, 338, 307, 421, 0, 417, 197, 0, 217, 218, 0, 215, 298, 311,
  0, 0, 212, 221, 309, 0, 292, 203, 214, 0, 0, 203, 205, 301, 309, 0, 0, 214, 218, 414, 0, 417,
  310, 351, 0, 0, 320, 325, 210, 0, 221, 441, 417, 0, 0, 342, 324, 206, 0, 222, 0, 201, 201, 309,
  0, 339, 222, 200, 0, 0, 313, 324, 322, 0, 314, 423, 425, 0, 0, 442, 410, 294, 0, 319, 408, 460,
  0, 0, 506, 519, 218, 224, 0, 204, 0, 223, 318, 308, 0, 0, 416, 415, 309, 0, 306, 204, 204, 0, 0,
  309, 304, 320, 0, 304, 213, 209, 0, 0, 207, 215]

theorem paths_eq : openPaths subDepth (top 485) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 485) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 4 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 12 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 13 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 16 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 17 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 18 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 20 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 21 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 22 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 25 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 26 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 29 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 31 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 34 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 35 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 36 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 39 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 40 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 44 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 48 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 52 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 53 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 54 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 57 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 61 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 63 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 66 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 67 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 71 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 75 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 79 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 81 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 83 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 86 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 89 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 94 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 98 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 102 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 106 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 107 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 110 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 115 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 117 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 121 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 130 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 133 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 138 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 140 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 142 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 145 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 146 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 147 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 149 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 151 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 155 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 159 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 163 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 165 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 170 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 174 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 178 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 182 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 187 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 190 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 195 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 197 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 199 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 203 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 207 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 212 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 217 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 221 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 226 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 228 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 231 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 232 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 235 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 236 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 239 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 241 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 244 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 245 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 252 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 256 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 265 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 485) :=
  covered_of_runs (top_valid 485) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part485
