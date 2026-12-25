import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 235 of 530 (188 runs). -/

namespace Collatz.Floor40.Part235

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6,
  70, 38, 102, 86, 54, 118, 30, 94, 126, 1, 65, 33, 97, 17, 81, 49, 9, 73, 41, 105, 25, 89, 57,
  121, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 61, 3, 67, 19, 51, 115, 75, 43, 107, 7, 39, 103,
  87]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  401, 0, 413, 297, 297, 0, 0, 425, 425, 547, 0, 507, 341, 302, 0, 0, 406, 404, 321, 0, 300, 203,
  203, 0, 0, 415, 424, 324, 0, 317, 206, 237, 0, 0, 307, 310, 204, 0, 204, 312, 296, 0, 206, 0,
  211, 528, 510, 0, 0, 402, 423, 391, 0, 400, 305, 324, 0, 0, 222, 208, 310, 0, 297, 309, 305, 0,
  0, 418, 419, 501, 0, 515, 605, 584, 0, 0, 493, 496, 436, 0, 395, 522, 519, 0, 0, 423, 425, 423,
  0, 437, 324, 295, 0, 225, 0, 203, 320, 312, 0, 0, 209, 210, 324, 0, 302, 409, 409, 0, 0, 307,
  312, 204, 0, 201, 299, 303, 0, 0, 424, 409, 497, 0, 498, 448, 405, 0, 0, 415, 410, 312, 0, 321,
  217, 212, 0, 0, 315, 309, 214, 0, 218, 291, 311, 0, 0, 304, 296, 431, 0, 422, 0, 219, 224, 309,
  0, 295, 205, 223, 0, 225, 0, 239, 329, 316, 0, 225, 0, 202, 316, 343, 0, 0, 398, 405, 309, 0,
  323, 221, 208, 0, 0, 295, 315, 208, 0, 215, 211, 210, 0, 408, 0, 416, 318, 310, 0, 0, 210, 220,
  337, 0, 313, 485, 509, 0, 0, 398, 425, 426, 0, 433, 315, 299, 0, 196, 0, 204, 331, 305, 0, 0,
  203, 201, 309, 0, 336, 395, 430, 0, 0, 313, 295, 208, 0, 202, 198, 210, 0, 0, 305, 307, 209, 219,
  0, 203, 204, 0, 310, 0, 307, 211, 197, 0, 310, 323, 0, 411, 0, 392, 299, 303, 0, 202, 0, 205,
  311, 312, 0, 0, 200, 204, 212, 206, 0, 217, 0, 201, 301, 313, 0, 201, 0, 208]

theorem paths_eq : openPaths subDepth (top 235) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 235) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 9 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 11 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 12 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 17 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 25 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 34 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 36 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 49 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 50 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 51 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 54 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 58 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 62 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 64 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 68 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 69 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 71 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 72 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 73 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 76 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 77 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 78 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 80 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 81 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 82 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 85 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 86 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 87 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 89 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 91 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 96 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 100 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 104 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 106 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 110 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 114 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 118 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 119 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 120 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 122 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 123 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 124 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 127 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 128 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 131 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 136 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 138 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 142 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 146 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 149 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 152 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 155 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 159 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 168 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 172 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 173 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 176 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 181 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 183 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 193 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 201 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 205 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 206 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 207 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 209 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 211 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 216 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 220 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 224 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 226 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 230 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 234 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 239 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 243 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 248 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 252 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 255 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 257 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 259 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 264 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 268 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 271 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 276 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 279 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 235) :=
  covered_of_runs (top_valid 235) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part235
