import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 82 of 530 (184 runs). -/

namespace Collatz.Floor40.Part082

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 48, 112, 8, 40, 104, 2, 34, 98, 18, 82, 50, 114, 10, 74, 42, 122, 6, 70, 38,
  102, 22, 86, 54, 118, 14, 78, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35,
  99, 19, 51, 115, 27, 91, 59, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  207, 0, 225, 303, 304, 0, 234, 0, 211, 224, 209, 0, 0, 303, 306, 323, 0, 309, 404, 406, 0, 0,
  217, 232, 197, 225, 0, 0, 304, 310, 0, 205, 206, 227, 199, 0, 0, 299, 329, 433, 0, 424, 314, 295,
  0, 0, 200, 211, 299, 0, 320, 301, 299, 0, 0, 222, 219, 208, 0, 231, 0, 235, 207, 296, 0, 318,
  409, 421, 0, 0, 306, 329, 209, 0, 201, 408, 392, 0, 0, 520, 506, 299, 0, 304, 419, 408, 0, 0,
  219, 202, 306, 0, 312, 0, 203, 209, 221, 0, 203, 311, 304, 0, 0, 308, 313, 434, 0, 403, 392, 403,
  0, 0, 518, 518, 330, 0, 317, 418, 401, 0, 0, 304, 324, 200, 0, 199, 403, 406, 0, 0, 335, 298,
  612, 0, 614, 511, 501, 0, 0, 420, 416, 497, 0, 477, 407, 403, 0, 0, 486, 522, 306, 0, 307, 432,
  413, 0, 0, 311, 312, 414, 0, 419, 319, 317, 0, 0, 201, 207, 314, 0, 303, 217, 202, 0, 0, 209,
  205, 414, 407, 0, 0, 319, 309, 201, 0, 210, 301, 299, 0, 0, 509, 538, 418, 0, 406, 405, 406, 0,
  0, 319, 310, 309, 0, 324, 208, 210, 0, 0, 417, 438, 303, 0, 324, 207, 195, 0, 207, 0, 200, 302,
  322, 0, 297, 0, 316, 216, 201, 0, 0, 211, 212, 413, 414, 0, 0, 308, 301, 406, 0, 414, 516, 505,
  0, 0, 297, 312, 409, 0, 412, 320, 317, 0, 0, 201, 204, 442, 0, 414, 301, 301, 0, 0, 232, 207,
  321, 0, 313, 209, 211, 0, 0, 300, 332, 208, 199, 0]

theorem paths_eq : openPaths subDepth (top 82) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 82) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 80 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 81 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 84 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 85 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 89 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 100 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 126 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 127 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 131 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 132 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 134 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 135 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 136 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 139 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 140 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 141 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 143 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 144 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 145 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 148 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 149 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 150 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 153 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 154 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 158 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 161 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 163 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 168 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 171 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 176 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 178 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 182 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 186 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 190 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 191 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 192 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 194 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 195 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 196 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 200 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 203 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 208 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 209 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 212 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 216 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 220 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 224 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 229 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 231 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 232 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 236 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 239 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 240 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 241 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 244 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 246 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 248 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 250 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 255 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 257 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 259 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 264 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 267 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 272 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 276 := forall_lt_chunk a97 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 82) :=
  covered_of_runs (top_valid 82) paths_eq (by decide) (by decide)
    (fun i hi => a98 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part082
