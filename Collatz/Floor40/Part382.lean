import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 382 of 530 (188 runs). -/

namespace Collatz.Floor40.Part382

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6,
  70, 38, 102, 22, 86, 54, 94, 62, 126, 1, 65, 33, 97, 17, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 21, 85, 53, 117, 77, 45, 109, 29, 35, 99, 19, 83, 115, 11, 75, 43, 7, 71, 103, 55]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 393, 409, 495, 0, 508, 326, 307, 0, 0, 394, 411, 309, 0, 315, 221, 203, 0, 0, 429, 427, 306,
  0, 308, 204, 230, 0, 0, 331, 320, 315, 0, 333, 405, 411, 0, 212, 0, 208, 310, 308, 0, 0, 203,
  209, 413, 0, 411, 297, 319, 0, 0, 430, 420, 494, 0, 508, 307, 359, 0, 0, 421, 399, 312, 0, 294,
  213, 204, 0, 0, 492, 500, 399, 0, 404, 595, 597, 0, 0, 512, 500, 410, 0, 405, 321, 300, 0, 0,
  419, 424, 521, 0, 518, 306, 293, 0, 0, 214, 204, 199, 0, 239, 0, 305, 313, 198, 0, 206, 419, 432,
  0, 0, 301, 319, 505, 0, 504, 420, 435, 0, 0, 390, 475, 305, 0, 303, 213, 203, 0, 0, 316, 300,
  302, 0, 305, 398, 436, 0, 0, 325, 308, 401, 0, 402, 309, 306, 0, 0, 206, 208, 319, 0, 338, 216,
  204, 0, 0, 205, 226, 219, 0, 219, 317, 331, 0, 0, 213, 208, 303, 0, 327, 237, 220, 0, 0, 414,
  415, 302, 0, 327, 230, 206, 0, 207, 0, 196, 321, 305, 0, 0, 204, 213, 301, 0, 302, 310, 291, 0,
  0, 409, 401, 419, 0, 419, 342, 306, 0, 0, 403, 406, 480, 0, 494, 307, 311, 0, 0, 197, 213, 208,
  0, 211, 0, 300, 298, 201, 0, 210, 397, 434, 0, 0, 300, 316, 217, 207, 0, 0, 306, 313, 228, 0,
  236, 207, 210, 0, 210, 197, 0, 0, 310, 323, 423, 0, 418, 339, 315, 0, 324, 0, 312, 323, 300, 0,
  0, 211, 209, 209, 0, 206, 200, 0, 230, 302, 310, 0, 206, 0, 214, 214, 0, 194]

theorem paths_eq : openPaths subDepth (top 382) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 382) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 10 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 14 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 28 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 30 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 34 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 40 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 47 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 49 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 53 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 54 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 56 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 57 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 61 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 62 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 65 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 70 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 71 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 72 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 74 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 75 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 76 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 79 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 80 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 81 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 83 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 85 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 89 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 90 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 92 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 93 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 97 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 101 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 104 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 108 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 109 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 113 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 114 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 116 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 117 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 118 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 121 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 122 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 125 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 130 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 132 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 135 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 136 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 140 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 143 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 145 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 150 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 153 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 158 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 162 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 170 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 176 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 179 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 183 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 187 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 195 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 200 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 201 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 203 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 205 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 209 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 210 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 212 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 213 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 217 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 221 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 224 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 228 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 229 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 233 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 238 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 240 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 244 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 252 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 254 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 256 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 262 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 267 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 272 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 274 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 279 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 382) :=
  covered_of_runs (top_valid 382) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part382
