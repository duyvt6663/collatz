import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 517 of 530 (184 runs). -/

namespace Collatz.Floor40.Part517

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 88, 56, 120, 2, 66, 34, 98, 82, 50, 114, 74, 26, 90, 122, 6, 70, 38,
  102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 99,
  19, 83, 51, 115, 11, 43, 107, 7, 71, 39, 103, 23, 87, 55, 119, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  299, 0, 304, 426, 411, 0, 0, 305, 323, 204, 0, 202, 313, 303, 0, 0, 232, 205, 209, 0, 214, 223,
  197, 0, 0, 298, 310, 219, 0, 200, 0, 205, 208, 322, 0, 309, 298, 310, 0, 0, 403, 428, 200, 204,
  0, 0, 298, 299, 212, 0, 218, 0, 214, 207, 0, 213, 205, 310, 0, 319, 0, 196, 222, 316, 0, 320,
  410, 420, 0, 0, 531, 490, 412, 0, 409, 407, 423, 0, 0, 320, 302, 201, 0, 199, 318, 307, 0, 0,
  309, 308, 409, 0, 405, 319, 296, 0, 0, 198, 200, 343, 0, 317, 210, 218, 0, 0, 203, 210, 410, 425,
  0, 0, 307, 315, 223, 0, 217, 307, 319, 0, 0, 522, 504, 406, 0, 408, 396, 409, 0, 0, 320, 291,
  300, 0, 309, 412, 403, 0, 0, 522, 484, 429, 0, 408, 504, 498, 0, 0, 598, 590, 495, 0, 516, 419,
  434, 0, 0, 223, 203, 207, 199, 0, 0, 316, 301, 416, 0, 406, 312, 311, 0, 0, 225, 241, 309, 0,
  299, 431, 409, 0, 0, 315, 320, 407, 0, 430, 500, 489, 0, 0, 306, 320, 428, 0, 407, 288, 319, 0,
  0, 215, 214, 219, 0, 202, 321, 295, 0, 222, 0, 209, 223, 216, 0, 0, 301, 298, 315, 0, 306, 408,
  405, 0, 0, 211, 237, 217, 210, 0, 0, 307, 315, 308, 322, 0, 0, 213, 201, 399, 0, 443, 304, 310,
  0, 0, 310, 313, 424, 0, 440, 515, 504, 0, 0, 434, 413, 197, 209, 0, 0, 294, 328, 197, 0, 212,
  305, 313, 0, 0, 432, 420, 298, 0, 301, 204, 202, 0]

theorem paths_eq : openPaths subDepth (top 517) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 517) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 72 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 88 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 94 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 99 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 102 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 109 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 113 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 117 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 123 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 125 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 126 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 127 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 131 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 134 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 136 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 139 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 140 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 141 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 143 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 144 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 145 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 148 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 149 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 150 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 152 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 153 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 154 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 158 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 163 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 165 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 167 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 169 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 174 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 177 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 178 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 182 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 185 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 186 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 194 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 201 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 205 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 210 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 215 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 218 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 220 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 224 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 229 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 231 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 235 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 237 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 239 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 241 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 245 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 248 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 249 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 250 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 253 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 254 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 256 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 264 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 517) :=
  covered_of_runs (top_valid 517) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part517
