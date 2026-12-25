import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 50 of 52 (212 runs). -/

namespace Collatz.Floor36.Part050

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102,
  22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 33, 97, 17, 49, 113, 9, 73, 41, 105, 25, 89,
  57, 121, 53, 117, 13, 77, 45, 61, 125, 67, 35, 99, 19, 83, 11, 75, 43, 107, 27, 91, 59, 123, 7,
  71, 39, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 259, 259, 349, 0, 357, 265, 263, 0, 0, 340, 364, 465, 0, 459, 355, 342, 0, 0, 261, 258, 456,
  0, 453, 351, 380, 0, 0, 464, 454, 587, 0, 557, 356, 362, 0, 0, 480, 449, 372, 0, 367, 261, 246,
  0, 0, 482, 453, 362, 0, 357, 255, 238, 0, 0, 361, 357, 254, 0, 253, 358, 349, 0, 0, 160, 144,
  263, 0, 267, 264, 0, 250, 349, 362, 0, 0, 275, 244, 469, 0, 459, 356, 357, 0, 0, 261, 250, 353,
  0, 362, 565, 577, 0, 0, 454, 473, 442, 0, 458, 367, 348, 0, 0, 465, 469, 364, 0, 345, 463, 458,
  0, 0, 543, 574, 669, 0, 647, 560, 546, 0, 0, 453, 457, 571, 0, 553, 350, 370, 0, 0, 263, 246,
  253, 0, 245, 197, 154, 0, 0, 355, 350, 255, 0, 249, 461, 447, 0, 0, 382, 350, 477, 0, 465, 552,
  595, 0, 0, 354, 359, 452, 0, 461, 341, 365, 0, 0, 262, 248, 453, 0, 454, 356, 370, 0, 184, 153,
  0, 0, 245, 258, 248, 0, 238, 0, 261, 246, 343, 0, 359, 341, 357, 0, 0, 245, 260, 245, 0, 242,
  145, 156, 0, 0, 351, 364, 250, 0, 245, 448, 458, 0, 0, 387, 364, 240, 0, 241, 167, 152, 0, 0,
  350, 368, 240, 0, 257, 246, 247, 0, 0, 158, 155, 244, 0, 245, 0, 241, 296, 351, 0, 359, 282, 248,
  0, 0, 249, 258, 157, 0, 157, 257, 0, 253, 360, 358, 0, 0, 360, 377, 470, 0, 464, 147, 161, 0, 0,
  245, 244, 353, 0, 381, 263, 249, 0, 0, 355, 347, 235, 0, 253, 230, 249, 0, 353, 0, 363, 246, 245,
  0, 0, 456, 453, 355, 0, 355, 461, 466, 0, 0, 545, 548, 355, 0, 363, 485, 442, 0, 0, 362, 372,
  247, 0, 265, 448, 468, 0, 0, 363, 354]

theorem paths_eq : openPaths subDepth (top 50) = paths := by decide +kernel

theorem paths_len : paths.length = 106 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 50) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 19 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 21 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 23 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 28 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 30 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 32 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 33 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 37 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 38 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 39 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 42 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 46 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 47 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 48 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 51 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 55 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 57 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 60 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 64 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 68 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 72 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 76 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 78 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 80 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 81 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 85 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 87 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 90 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 91 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 94 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 95 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 96 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 98 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 99 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 103 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 104 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 105 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 108 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 109 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 112 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 113 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 114 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 116 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 117 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 118 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 121 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 122 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 123 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 125 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 126 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 130 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 134 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 139 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 141 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 144 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 145 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 148 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 150 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 152 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 153 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 154 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 157 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 159 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 161 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 162 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 166 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 168 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 170 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 171 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 174 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 179 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 184 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 186 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 189 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 193 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 197 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 202 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 204 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 207 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 208 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 211 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 213 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 220 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 222 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 226 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 231 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 236 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 239 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 241 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 246 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 251 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 253 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 257 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 258 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 260 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 265 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 267 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 270 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 274 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 276 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 280 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 284 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 286 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 290 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 291 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 294 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 295 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 298 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 299 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 300 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 303 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 304 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 307 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 309 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 312 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 313 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 316 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 318 := forall_lt_chunk a125 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 50) :=
  covered_of_runs (top_valid 50) paths_eq (by decide) (by decide)
    (fun i hi => a126 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part050
