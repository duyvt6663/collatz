import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 170 of 530 (184 runs). -/

namespace Collatz.Floor40.Part170

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 48, 112, 8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 12, 76, 44, 108, 28, 92,
  60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 5, 69, 37, 101, 21, 85, 53, 93, 61, 125, 67, 35, 99,
  19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 79, 31, 95, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  208, 217, 0, 218, 0, 219, 316, 301, 0, 0, 199, 204, 312, 0, 309, 0, 211, 214, 207, 0, 199, 305,
  312, 0, 0, 326, 303, 429, 0, 436, 209, 209, 0, 0, 300, 306, 305, 0, 326, 432, 422, 0, 205, 0,
  210, 315, 301, 0, 0, 205, 205, 308, 0, 295, 211, 219, 0, 0, 419, 417, 299, 0, 303, 318, 301, 0,
  0, 422, 410, 507, 0, 498, 401, 405, 0, 0, 204, 210, 326, 0, 290, 314, 299, 0, 0, 414, 420, 406,
  0, 403, 294, 304, 0, 0, 470, 433, 491, 0, 519, 200, 224, 0, 201, 0, 205, 330, 310, 0, 0, 415,
  397, 299, 0, 300, 209, 219, 0, 0, 303, 316, 425, 0, 400, 337, 314, 0, 0, 194, 228, 306, 0, 304,
  502, 494, 0, 0, 410, 411, 412, 0, 413, 299, 319, 0, 0, 310, 315, 408, 0, 411, 505, 513, 0, 0,
  410, 427, 504, 0, 504, 615, 594, 0, 0, 514, 520, 407, 0, 404, 0, 301, 310, 403, 0, 413, 332, 303,
  0, 0, 204, 222, 310, 0, 311, 213, 206, 0, 0, 208, 207, 211, 0, 208, 308, 301, 0, 0, 202, 201,
  211, 213, 0, 0, 311, 297, 203, 0, 209, 313, 308, 0, 0, 437, 429, 332, 0, 303, 205, 203, 0, 0,
  324, 301, 408, 0, 416, 498, 501, 0, 0, 402, 410, 405, 0, 418, 314, 331, 0, 0, 209, 194, 322, 0,
  313, 211, 216, 0, 0, 318, 304, 304, 0, 308, 431, 414, 0, 208, 0, 203, 301, 312, 0, 0, 201, 202,
  216, 257, 0, 214, 211, 0, 0, 318, 299, 221, 206, 0]

theorem paths_eq : openPaths subDepth (top 170) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 170) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 58 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 59 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 62 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 64 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 68 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 82 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 86 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 87 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 89 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 91 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 95 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 96 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 98 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 100 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 105 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 109 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 110 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 113 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 118 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 120 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 122 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 124 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 129 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 132 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 133 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 136 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 137 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 138 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 140 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 142 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 146 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 149 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 150 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 151 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 154 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 155 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 156 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 158 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 159 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 160 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 163 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 164 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 165 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 170 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 180 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 183 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 207 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 211 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 215 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 220 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 222 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 224 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 225 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 226 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 229 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 230 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 231 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 233 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 235 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 240 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 243 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 248 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 251 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 253 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 257 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 259 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 264 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 268 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 272 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 170) :=
  covered_of_runs (top_valid 170) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part170
