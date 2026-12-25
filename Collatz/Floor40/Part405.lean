import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 405 of 530 (188 runs). -/

namespace Collatz.Floor40.Part405

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 10, 74, 42, 106, 26, 90, 58, 122, 70,
  38, 102, 22, 86, 54, 118, 14, 78, 110, 1, 65, 33, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 53, 45, 93, 61, 125, 3, 35, 99, 51, 115, 27, 91, 59, 71, 23, 87, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 307, 295, 412, 0, 418, 304, 328, 0, 0, 226, 205, 445, 0, 433, 540, 498, 0, 0, 307, 311, 413,
  0, 419, 211, 201, 0, 0, 315, 304, 194, 197, 0, 0, 217, 205, 297, 0, 301, 328, 305, 0, 0, 404,
  423, 197, 0, 210, 305, 322, 0, 0, 334, 328, 404, 0, 398, 413, 430, 0, 0, 292, 317, 418, 0, 415,
  504, 518, 0, 0, 518, 502, 406, 0, 400, 401, 445, 0, 0, 319, 304, 505, 0, 512, 402, 414, 0, 0,
  592, 612, 530, 0, 505, 308, 309, 0, 0, 407, 412, 306, 0, 310, 227, 200, 0, 0, 293, 310, 206, 0,
  207, 197, 208, 0, 418, 0, 459, 350, 304, 0, 0, 205, 206, 292, 0, 300, 509, 502, 0, 0, 413, 396,
  413, 0, 404, 314, 303, 0, 223, 0, 221, 321, 329, 0, 0, 212, 204, 314, 0, 299, 432, 400, 0, 0,
  343, 333, 234, 0, 206, 205, 215, 0, 0, 309, 325, 214, 212, 0, 325, 0, 315, 199, 211, 0, 0, 213,
  217, 295, 320, 0, 0, 201, 206, 414, 0, 427, 315, 299, 0, 0, 490, 510, 423, 0, 398, 421, 427, 0,
  0, 296, 307, 203, 0, 201, 298, 294, 0, 0, 312, 330, 424, 0, 405, 300, 315, 0, 0, 401, 417, 333,
  0, 307, 204, 210, 0, 0, 329, 319, 207, 0, 207, 207, 203, 0, 0, 223, 209, 0, 196, 212, 322, 0,
  339, 218, 216, 0, 0, 297, 305, 397, 391, 0, 0, 324, 304, 0, 225, 205, 293, 0, 341, 0, 346, 320,
  214, 0, 199, 201, 206, 0, 205, 215, 0, 205, 209, 0, 0, 300, 314, 207, 208, 0]

theorem paths_eq : openPaths subDepth (top 405) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 405) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 34 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 49 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 57 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 58 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 62 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 65 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 66 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 67 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 70 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 71 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 72 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 74 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 75 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 76 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 80 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 81 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 83 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 84 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 85 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 88 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 89 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 90 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 93 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 97 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 98 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 101 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 106 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 108 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 112 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 116 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 117 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 121 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 125 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 126 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 127 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 130 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 131 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 132 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 134 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 136 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 141 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 145 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 149 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 151 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 155 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 159 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 164 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 168 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 171 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 176 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 178 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 183 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 185 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 187 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 191 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 192 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 194 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 195 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 196 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 200 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 204 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 208 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 210 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 212 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 214 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 218 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 221 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 226 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 228 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 232 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 238 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 247 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 249 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 256 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 260 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 263 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 267 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 271 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 277 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 405) :=
  covered_of_runs (top_valid 405) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part405
