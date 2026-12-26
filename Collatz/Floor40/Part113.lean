import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 113 of 530 (184 runs). -/

namespace Collatz.Floor40.Part113

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 80, 48, 112, 24, 88, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28,
  92, 60, 2, 66, 34, 98, 18, 82, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 69, 37, 101, 13, 77, 45, 109, 29, 61, 125, 3, 67, 35, 99,
  19, 83, 51, 115, 11, 75, 43, 27, 91, 59, 123, 7, 71, 103, 55, 15, 79, 47, 111, 31, 95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 210, 198, 315, 0, 315, 307, 319, 0, 0, 430, 412, 232, 205, 0, 0, 310, 301, 218, 0, 206, 0,
  200, 205, 313, 0, 294, 0, 202, 204, 300, 0, 326, 405, 437, 0, 0, 507, 495, 411, 0, 408, 425, 403,
  0, 0, 353, 298, 211, 0, 207, 310, 298, 0, 0, 295, 305, 414, 0, 409, 334, 290, 0, 0, 237, 221,
  301, 0, 309, 202, 222, 0, 0, 209, 216, 408, 413, 0, 0, 320, 295, 198, 0, 201, 297, 319, 0, 0,
  212, 205, 305, 0, 306, 0, 214, 209, 303, 0, 304, 424, 427, 0, 0, 306, 299, 234, 0, 201, 431, 423,
  0, 0, 521, 484, 307, 0, 312, 426, 420, 0, 0, 508, 495, 666, 0, 597, 519, 519, 0, 0, 411, 442,
  507, 0, 519, 442, 402, 0, 0, 419, 427, 301, 0, 311, 204, 203, 0, 0, 321, 356, 310, 0, 302, 406,
  424, 0, 0, 412, 421, 315, 0, 329, 412, 428, 0, 0, 513, 516, 0, 212, 209, 300, 0, 296, 203, 212,
  0, 300, 0, 297, 216, 219, 0, 0, 399, 409, 306, 0, 299, 231, 192, 0, 201, 0, 206, 314, 292, 0, 0,
  397, 423, 304, 0, 298, 211, 209, 0, 0, 314, 287, 525, 0, 539, 425, 412, 0, 0, 411, 449, 327, 0,
  310, 331, 298, 0, 0, 209, 234, 205, 0, 203, 0, 297, 321, 197, 0, 211, 400, 408, 0, 0, 314, 289,
  211, 0, 196, 306, 299, 0, 203, 0, 212, 222, 0, 225, 0, 302, 327, 442, 0, 407, 315, 303, 0, 0,
  240, 215, 306, 0, 301, 203, 212, 0, 0, 204, 200]

theorem paths_eq : openPaths subDepth (top 113) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 113) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 61 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 69 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 88 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 104 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 108 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 109 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 112 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 113 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 116 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 118 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 121 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 122 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 123 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 125 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 126 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 127 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 130 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 131 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 132 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 134 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 135 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 136 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 139 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 140 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 143 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 148 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 150 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 153 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 154 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 157 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 158 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 161 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 163 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 166 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 170 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 173 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 177 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 184 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 185 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 210 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 213 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 214 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 217 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 218 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 221 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 223 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 228 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 233 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 237 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 238 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 242 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 246 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 249 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 254 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 113) :=
  covered_of_runs (top_valid 113) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part113
