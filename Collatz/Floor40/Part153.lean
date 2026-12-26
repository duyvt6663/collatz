import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 153 of 530 (184 runs). -/

namespace Collatz.Floor40.Part153

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 8, 72, 40, 104, 24, 88, 120, 4, 68, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92, 60,
  124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 3, 67, 35, 99,
  83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 103, 23, 87, 55, 119, 15, 47, 111, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  309, 0, 303, 212, 197, 0, 0, 201, 204, 0, 412, 451, 305, 0, 292, 207, 204, 0, 0, 301, 332, 220,
  0, 204, 327, 303, 0, 207, 0, 208, 215, 203, 0, 0, 309, 304, 208, 204, 0, 0, 228, 205, 302, 0,
  303, 314, 303, 0, 0, 409, 389, 421, 0, 431, 512, 487, 0, 0, 325, 323, 432, 0, 420, 323, 292, 0,
  0, 226, 232, 396, 0, 463, 328, 301, 0, 0, 485, 514, 411, 0, 399, 404, 412, 0, 0, 367, 319, 216,
  0, 219, 303, 316, 0, 0, 308, 302, 413, 0, 408, 328, 314, 0, 0, 215, 212, 418, 0, 427, 323, 324,
  0, 0, 205, 224, 199, 201, 0, 0, 308, 305, 313, 0, 302, 432, 419, 0, 0, 511, 524, 418, 0, 405,
  414, 417, 0, 0, 301, 290, 206, 0, 199, 294, 310, 0, 0, 411, 397, 496, 0, 537, 505, 524, 0, 0,
  607, 578, 322, 0, 335, 418, 398, 0, 0, 506, 501, 432, 0, 435, 200, 0, 216, 302, 324, 0, 0, 212,
  225, 300, 0, 321, 423, 411, 0, 0, 307, 327, 198, 0, 210, 208, 205, 0, 0, 310, 313, 214, 205, 0,
  225, 0, 198, 301, 309, 0, 0, 314, 318, 409, 0, 414, 0, 207, 227, 307, 0, 321, 212, 195, 0, 0,
  310, 311, 203, 0, 198, 407, 415, 0, 0, 300, 303, 296, 0, 311, 414, 425, 0, 0, 495, 516, 406, 0,
  415, 210, 222, 0, 0, 307, 314, 201, 217, 0, 0, 210, 203, 310, 0, 301, 320, 324, 0, 0, 441, 410,
  199, 0, 202, 0, 219, 198, 297, 0, 313, 0, 194, 206]

theorem paths_eq : openPaths subDepth (top 153) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 153) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 60 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 64 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 81 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 82 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 86 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 90 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 94 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 96 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 98 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 100 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 105 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 107 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 109 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 114 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 119 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 122 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 124 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 127 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 128 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 129 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 131 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 132 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 133 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 137 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 141 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 145 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 146 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 147 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 149 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 150 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 151 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 154 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 155 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 156 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 159 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 160 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 163 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 164 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 165 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 170 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 177 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 181 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 185 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 189 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 194 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 202 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 206 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 209 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 212 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 215 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 220 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 222 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 225 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 226 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 233 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 235 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 238 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 239 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 240 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 242 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 244 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 248 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 253 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 263 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 153) :=
  covered_of_runs (top_valid 153) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part153
