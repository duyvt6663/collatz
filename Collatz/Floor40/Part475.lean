import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 475 of 530 (188 runs). -/

namespace Collatz.Floor40.Part475

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 116, 28, 60,
  124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 33, 97, 17, 81, 49, 9, 73, 105, 5, 69, 37, 117, 3, 67, 99,
  19, 83, 51, 115, 11, 43, 107, 91, 7, 71, 39, 103, 23, 87, 55, 119, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  203, 213, 0, 0, 310, 308, 205, 208, 0, 0, 205, 212, 304, 0, 293, 305, 307, 0, 0, 427, 414, 406,
  0, 409, 515, 495, 0, 0, 306, 309, 419, 0, 427, 325, 326, 0, 0, 206, 202, 403, 0, 402, 310, 305,
  0, 0, 431, 429, 318, 0, 303, 219, 204, 0, 0, 310, 309, 207, 0, 207, 307, 307, 0, 209, 0, 202, 0,
  200, 213, 209, 205, 0, 0, 300, 306, 296, 0, 335, 407, 418, 0, 0, 509, 562, 389, 0, 404, 426, 431,
  0, 0, 312, 301, 207, 0, 211, 331, 312, 0, 0, 429, 412, 525, 0, 496, 501, 500, 0, 0, 612, 586,
  314, 0, 303, 418, 428, 0, 0, 510, 506, 418, 0, 411, 295, 312, 0, 0, 225, 215, 414, 0, 449, 328,
  294, 0, 0, 220, 207, 215, 200, 0, 0, 314, 316, 209, 0, 217, 298, 310, 0, 0, 319, 301, 411, 0,
  409, 415, 410, 0, 0, 314, 322, 412, 0, 411, 501, 502, 0, 313, 305, 0, 0, 201, 218, 299, 0, 298,
  419, 442, 0, 0, 308, 307, 229, 204, 0, 0, 306, 293, 212, 219, 0, 287, 0, 292, 210, 216, 0, 0,
  223, 225, 216, 202, 0, 203, 199, 0, 0, 311, 309, 207, 227, 0, 0, 209, 215, 334, 0, 306, 321, 314,
  0, 0, 403, 415, 217, 0, 202, 0, 201, 237, 324, 0, 304, 0, 200, 197, 0, 307, 334, 205, 0, 222,
  405, 398, 0, 0, 300, 307, 333, 0, 334, 402, 414, 0, 0, 502, 491, 397, 0, 447, 0, 207, 220, 299,
  0, 314, 211, 210, 0, 0, 297, 317, 421, 0, 418, 308, 302, 0, 0, 199, 228]

theorem paths_eq : openPaths subDepth (top 475) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 475) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 24 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 25 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 28 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 30 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 32 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 34 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 84 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 87 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 88 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 92 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 96 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 100 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 101 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 102 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 104 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 105 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 106 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 109 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 110 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 111 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 114 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 115 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 118 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 119 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 120 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 122 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 124 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 129 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 131 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 133 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 138 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 143 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 147 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 151 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 153 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 155 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 156 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 157 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 161 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 164 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 165 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 166 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 168 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 172 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 176 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 178 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 182 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 187 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 189 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 194 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 199 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 202 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 208 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 210 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 215 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 218 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 220 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 224 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 227 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 231 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 235 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 239 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 243 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 244 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 248 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 251 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 253 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 256 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 257 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 258 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 260 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 263 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 266 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 271 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 273 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 277 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 475) :=
  covered_of_runs (top_valid 475) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part475
