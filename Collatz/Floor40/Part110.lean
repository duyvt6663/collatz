import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 110 of 530 (188 runs). -/

namespace Collatz.Floor40.Part110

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
  0, 417, 427, 308, 0, 321, 212, 213, 0, 0, 307, 324, 206, 0, 209, 325, 306, 0, 205, 0, 212, 327,
  318, 0, 0, 411, 416, 337, 0, 306, 207, 223, 0, 0, 414, 423, 506, 0, 494, 319, 302, 0, 0, 399,
  430, 215, 0, 206, 0, 201, 213, 297, 0, 299, 429, 405, 0, 0, 306, 298, 218, 0, 207, 300, 293, 0,
  0, 295, 297, 205, 0, 210, 215, 207, 0, 302, 300, 0, 0, 205, 202, 412, 0, 415, 310, 340, 0, 0,
  325, 313, 424, 0, 446, 505, 506, 0, 0, 413, 390, 429, 0, 415, 496, 489, 0, 0, 353, 301, 390, 0,
  414, 417, 400, 0, 0, 533, 514, 533, 0, 504, 629, 613, 0, 0, 308, 307, 225, 0, 219, 206, 221, 0,
  312, 0, 346, 222, 197, 0, 0, 438, 397, 329, 0, 321, 509, 513, 0, 0, 429, 400, 408, 0, 399, 309,
  309, 0, 0, 205, 204, 313, 0, 303, 300, 310, 0, 0, 433, 425, 310, 318, 0, 0, 341, 304, 414, 0,
  409, 308, 0, 301, 206, 204, 0, 215, 0, 223, 307, 311, 0, 215, 0, 217, 204, 198, 0, 0, 297, 302,
  205, 0, 197, 206, 227, 0, 0, 400, 393, 319, 0, 317, 211, 215, 0, 0, 315, 303, 220, 0, 198, 301,
  315, 0, 209, 0, 207, 229, 207, 0, 0, 203, 207, 207, 198, 0, 0, 335, 326, 440, 0, 399, 505, 487,
  0, 0, 309, 321, 409, 0, 405, 297, 306, 0, 0, 220, 209, 399, 0, 448, 307, 306, 0, 0, 209, 203,
  300, 0, 305, 304, 320, 0, 0, 396, 419, 207, 203, 0, 0, 303, 308, 204, 0, 210]

theorem paths_eq : openPaths subDepth (top 110) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 110) paths groups i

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
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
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
theorem a40 : A 106 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 108 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 110 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 111 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 112 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 115 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 116 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 117 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 119 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 120 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 121 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 124 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 126 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 130 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 134 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 139 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 140 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 143 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 144 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 145 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 149 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 150 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 152 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 154 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 159 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 162 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 166 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 167 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 169 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 173 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 176 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 179 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 183 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 187 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 192 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 197 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 201 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 205 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 207 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 210 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 215 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 219 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 222 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 226 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 231 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 236 := forall_lt_chunk a85 (by decide +kernel)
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
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 274 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 278 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 110) :=
  covered_of_runs (top_valid 110) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part110
