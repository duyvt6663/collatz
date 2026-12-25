import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 172 of 530 (188 runs). -/

namespace Collatz.Floor40.Part172

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 48, 112, 8, 72, 88, 56, 120, 76, 44, 108, 28, 2, 18, 82, 50, 10, 42, 106, 26, 90, 58, 122, 6,
  70, 38, 102, 22, 86, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 67,
  35, 99, 11, 75, 43, 107, 27, 59, 123, 7, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 205, 211, 193, 201, 0, 0, 299, 307, 213, 0, 205, 312, 310, 0, 0, 294, 304, 298, 0, 311, 400,
  395, 0, 0, 243, 209, 315, 0, 313, 207, 208, 0, 0, 202, 212, 212, 0, 213, 324, 315, 0, 0, 206,
  203, 222, 0, 254, 0, 207, 211, 213, 199, 0, 0, 322, 301, 423, 0, 398, 313, 307, 0, 0, 208, 199,
  294, 0, 317, 410, 407, 0, 0, 290, 295, 202, 0, 204, 335, 343, 0, 0, 207, 212, 311, 0, 316, 0,
  212, 197, 342, 0, 318, 390, 415, 0, 0, 300, 300, 209, 0, 205, 421, 418, 0, 0, 502, 520, 313, 0,
  321, 414, 410, 0, 0, 417, 406, 302, 0, 323, 397, 424, 0, 0, 524, 505, 579, 0, 609, 503, 530, 0,
  0, 401, 397, 483, 0, 512, 401, 437, 0, 0, 517, 500, 302, 0, 308, 404, 410, 0, 0, 303, 325, 207,
  0, 200, 454, 456, 0, 0, 303, 314, 298, 0, 300, 410, 414, 0, 0, 496, 504, 404, 0, 415, 419, 406,
  0, 0, 294, 319, 213, 0, 217, 314, 308, 0, 0, 306, 334, 429, 0, 406, 312, 332, 0, 0, 211, 197,
  297, 0, 294, 200, 203, 0, 0, 205, 220, 0, 213, 209, 315, 0, 305, 204, 216, 0, 300, 0, 303, 209,
  215, 0, 0, 436, 429, 309, 0, 311, 233, 198, 0, 209, 0, 208, 332, 316, 0, 0, 213, 218, 199, 205,
  0, 0, 323, 288, 418, 0, 412, 305, 324, 0, 0, 211, 221, 306, 0, 308, 434, 409, 0, 0, 292, 358,
  421, 0, 419, 522, 515, 0, 0, 309, 334, 421, 0, 411, 309, 313, 0, 0, 227, 214]

theorem paths_eq : openPaths subDepth (top 172) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 172) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 55 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 57 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 74 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 82 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 86 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 94 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 98 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 102 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 103 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 106 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 124 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 125 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 126 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 128 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 129 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 130 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 133 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 135 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 137 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 138 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 139 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 142 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 143 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 144 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 147 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 148 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 152 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 156 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 157 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 161 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 164 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 166 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 169 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 170 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 171 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 173 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 174 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 175 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 179 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 183 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 187 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 189 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 193 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 202 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 208 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 212 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 216 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 219 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 223 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 224 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 231 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 235 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 240 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 245 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 248 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 250 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 255 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 258 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 259 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 263 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 266 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 267 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 268 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 271 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 273 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 277 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 172) :=
  covered_of_runs (top_valid 172) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part172
