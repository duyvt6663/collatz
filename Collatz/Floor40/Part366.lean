import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 366 of 530 (188 runs). -/

namespace Collatz.Floor40.Part366

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 8, 72, 40, 104, 88, 56, 120, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92,
  60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 9, 41, 105, 89, 5, 69, 21, 53, 117, 77, 45, 109, 3,
  67, 35, 99, 19, 83, 51, 11, 75, 43, 107, 27, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79,
  111, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  235, 203, 0, 198, 0, 206, 308, 299, 0, 202, 0, 217, 301, 311, 0, 0, 312, 315, 424, 0, 400, 0,
  201, 206, 309, 0, 308, 206, 211, 0, 195, 0, 248, 325, 299, 0, 0, 212, 208, 298, 0, 302, 423, 408,
  0, 0, 318, 323, 209, 0, 205, 302, 297, 0, 0, 398, 405, 525, 0, 498, 424, 411, 0, 0, 402, 424,
  328, 0, 322, 219, 213, 0, 0, 339, 327, 397, 0, 399, 315, 298, 0, 0, 424, 406, 513, 0, 500, 292,
  301, 0, 0, 397, 397, 314, 0, 301, 224, 203, 0, 0, 418, 413, 300, 0, 325, 198, 223, 0, 0, 309,
  297, 223, 0, 216, 298, 297, 0, 206, 0, 203, 502, 519, 0, 0, 423, 389, 417, 0, 423, 305, 314, 0,
  0, 204, 200, 296, 0, 288, 332, 298, 0, 0, 397, 417, 516, 0, 499, 631, 612, 0, 0, 513, 515, 437,
  0, 415, 504, 499, 0, 0, 406, 404, 418, 0, 417, 299, 323, 0, 216, 216, 0, 210, 0, 202, 320, 306,
  0, 219, 0, 213, 299, 0, 299, 224, 225, 0, 340, 315, 0, 425, 0, 401, 305, 316, 0, 205, 0, 203,
  306, 303, 0, 0, 233, 210, 301, 320, 0, 0, 402, 426, 287, 0, 311, 207, 211, 0, 0, 304, 341, 230,
  0, 225, 198, 204, 0, 405, 0, 408, 311, 319, 0, 0, 204, 196, 302, 0, 306, 500, 503, 0, 0, 404,
  416, 422, 0, 406, 287, 323, 0, 226, 0, 203, 316, 305, 0, 0, 216, 208, 330, 0, 302, 401, 399, 0,
  0, 323, 294, 202, 0, 223, 203, 215, 0, 0, 303, 304, 213, 255, 0, 206, 216, 0]

theorem paths_eq : openPaths subDepth (top 366) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 366) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 55 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 56 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 57 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 65 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 68 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 75 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 78 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 82 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 83 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 84 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 86 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 88 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 92 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 95 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 100 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 104 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 109 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 111 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 115 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 120 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 124 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 125 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 126 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 128 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 130 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 135 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 138 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 142 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 143 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 144 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 146 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 147 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 148 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 151 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 152 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 153 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 155 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 156 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 157 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 160 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 161 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 162 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 164 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 171 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 183 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 193 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 202 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 205 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 209 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 212 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 217 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 219 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 223 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 234 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 237 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 241 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 242 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 243 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 245 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 252 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 256 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 260 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 262 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 270 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 279 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 366) :=
  covered_of_runs (top_valid 366) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part366
