import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 115 of 530 (188 runs). -/

namespace Collatz.Floor40.Part115

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 8, 72, 40, 104, 24, 88, 56, 120, 68, 36, 100, 20, 84, 52, 116, 12, 76,
  108, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 33, 97, 49, 113, 25, 89, 57, 69, 21, 85, 117, 3, 67,
  35, 99, 19, 83, 51, 43, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 355, 319, 405, 0, 395, 302, 301, 0, 0, 225, 206, 300, 0, 304, 197, 210, 0, 0, 202, 218, 413,
  430, 0, 0, 292, 333, 198, 0, 242, 312, 293, 0, 0, 492, 490, 402, 0, 420, 406, 404, 0, 0, 304,
  308, 203, 211, 0, 0, 296, 332, 204, 0, 202, 311, 334, 0, 0, 423, 421, 303, 0, 300, 207, 218, 0,
  0, 203, 205, 304, 0, 305, 0, 207, 209, 237, 214, 0, 0, 319, 317, 292, 0, 326, 396, 443, 0, 0,
  420, 401, 329, 0, 301, 401, 443, 0, 0, 517, 535, 498, 0, 499, 404, 421, 0, 0, 421, 401, 346, 0,
  305, 498, 497, 0, 0, 435, 406, 585, 0, 586, 533, 489, 0, 0, 209, 224, 300, 0, 316, 0, 207, 208,
  225, 0, 206, 295, 308, 0, 0, 314, 310, 397, 0, 391, 417, 413, 0, 0, 496, 497, 300, 0, 295, 404,
  402, 0, 0, 318, 302, 222, 0, 205, 420, 414, 0, 0, 317, 304, 319, 0, 306, 0, 401, 401, 304, 0,
  295, 216, 0, 249, 308, 335, 0, 301, 0, 311, 229, 214, 0, 0, 207, 200, 0, 202, 202, 0, 206, 203,
  317, 0, 307, 0, 207, 211, 0, 321, 302, 403, 0, 399, 300, 323, 0, 0, 213, 208, 308, 0, 324, 205,
  210, 0, 0, 200, 216, 217, 0, 209, 205, 0, 207, 311, 304, 0, 0, 199, 206, 501, 0, 535, 427, 421,
  0, 0, 417, 441, 312, 0, 315, 219, 203, 0, 0, 319, 318, 298, 0, 322, 435, 404, 0, 0, 312, 301,
  222, 0, 210, 401, 412, 0, 0, 307, 313, 204, 0, 225, 0, 205, 208, 295, 0, 303]

theorem paths_eq : openPaths subDepth (top 115) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 115) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 36 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 38 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 49 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 97 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 98 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 99 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 101 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 102 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 103 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 106 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 107 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 110 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 111 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 112 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 115 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 116 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 117 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 119 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 120 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 121 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 125 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 128 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 132 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 136 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 140 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 143 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 144 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 145 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 148 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 149 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 152 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 154 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 158 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 162 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 163 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 167 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 170 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 173 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 176 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 180 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 183 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 186 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 191 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 196 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 200 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 205 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 207 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 209 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 211 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 216 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 219 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 224 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 228 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 232 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 237 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 239 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 240 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 241 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 244 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 245 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 248 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 253 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 255 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 258 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 259 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 263 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 267 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 268 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 272 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 277 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 281 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 115) :=
  covered_of_runs (top_valid 115) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part115
