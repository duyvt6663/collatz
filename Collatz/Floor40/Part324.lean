import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 324 of 530 (188 runs). -/

namespace Collatz.Floor40.Part324

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76,
  44, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 22, 86, 54, 118,
  14, 78, 46, 110, 30, 94, 62, 126, 65, 33, 97, 49, 113, 25, 89, 121, 5, 21, 85, 53, 3, 67, 35, 99,
  19, 83, 115, 107, 27, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 462, 454, 318, 0, 309, 203, 207, 0, 0, 312, 315, 223, 0, 212, 297, 309, 0, 216, 0, 215, 310,
  357, 0, 0, 429, 413, 311, 0, 309, 210, 201, 0, 0, 416, 425, 492, 0, 504, 309, 344, 0, 0, 417,
  417, 198, 0, 208, 0, 205, 214, 306, 0, 317, 413, 409, 0, 0, 308, 324, 211, 0, 202, 310, 317, 0,
  0, 316, 312, 211, 0, 199, 202, 217, 0, 314, 301, 0, 0, 205, 202, 442, 0, 417, 314, 324, 0, 0,
  333, 308, 424, 0, 438, 489, 510, 0, 0, 404, 414, 409, 0, 437, 490, 499, 0, 0, 300, 295, 406, 0,
  406, 410, 402, 0, 0, 514, 522, 513, 0, 502, 603, 580, 0, 0, 336, 304, 206, 0, 211, 213, 220, 0,
  329, 0, 310, 200, 219, 0, 0, 398, 443, 306, 0, 318, 545, 500, 0, 0, 424, 403, 428, 0, 408, 299,
  306, 0, 0, 213, 213, 316, 0, 305, 304, 306, 0, 0, 401, 418, 312, 339, 0, 0, 316, 305, 400, 0,
  417, 324, 0, 321, 209, 242, 0, 218, 0, 209, 313, 312, 0, 217, 0, 206, 212, 200, 0, 0, 318, 300,
  214, 0, 211, 215, 248, 0, 0, 406, 411, 293, 0, 303, 214, 212, 0, 0, 304, 310, 201, 0, 224, 302,
  317, 0, 208, 0, 213, 200, 226, 0, 0, 206, 199, 219, 213, 0, 0, 306, 323, 403, 0, 408, 494, 489,
  0, 0, 299, 321, 405, 0, 418, 301, 308, 0, 0, 213, 204, 418, 0, 406, 305, 306, 0, 0, 203, 225,
  313, 0, 303, 325, 308, 0, 0, 397, 403, 214, 206, 0, 0, 314, 308, 212, 0, 211]

theorem paths_eq : openPaths subDepth (top 324) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 324) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 36 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 38 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 55 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 69 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 85 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 89 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 93 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 94 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 97 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 98 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 99 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 101 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 102 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 103 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 107 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 110 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 111 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 112 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 115 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 116 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 117 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 119 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 120 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 121 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 124 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 126 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 130 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 134 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 139 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 140 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 143 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 144 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 145 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 148 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 149 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 150 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 152 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 154 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 159 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 162 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 167 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 169 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 173 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 176 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 179 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 183 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 187 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 192 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 197 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 201 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 205 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 206 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 209 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 216 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 220 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 225 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 235 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 237 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 239 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 240 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 241 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 245 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 248 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 250 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 255 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 264 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 273 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 324) :=
  covered_of_runs (top_valid 324) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part324
