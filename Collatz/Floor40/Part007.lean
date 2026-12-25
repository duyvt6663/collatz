import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 7 of 530 (188 runs). -/

namespace Collatz.Floor40.Part007

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 90, 58, 122, 22,
  54, 118, 14, 78, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 73, 41, 105, 25, 89, 57,
  121, 5, 37, 101, 85, 13, 77, 45, 109, 93, 61, 125, 3, 67, 99, 11, 75, 43, 27, 91, 111, 31, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 332, 312, 212, 0, 197, 412, 425, 0, 0, 305, 310, 212, 0, 200, 0, 211, 206, 293, 0, 317, 204,
  199, 0, 0, 301, 312, 316, 0, 302, 412, 413, 0, 0, 409, 407, 307, 0, 337, 401, 415, 0, 0, 511,
  549, 407, 0, 417, 524, 493, 0, 0, 516, 530, 622, 0, 596, 323, 305, 0, 0, 415, 404, 537, 0, 501,
  397, 418, 0, 0, 407, 404, 320, 0, 300, 204, 213, 0, 0, 339, 314, 498, 0, 510, 396, 409, 0, 0,
  416, 389, 321, 0, 320, 422, 429, 0, 0, 497, 517, 322, 0, 315, 409, 425, 0, 0, 315, 313, 205, 0,
  220, 417, 455, 0, 0, 331, 320, 211, 0, 212, 294, 298, 0, 0, 299, 298, 427, 0, 414, 0, 214, 215,
  321, 0, 299, 206, 197, 0, 205, 0, 205, 0, 214, 206, 317, 0, 303, 212, 199, 0, 0, 318, 317, 224,
  215, 0, 0, 211, 209, 309, 0, 309, 293, 304, 0, 0, 414, 415, 336, 0, 327, 207, 214, 0, 0, 446,
  418, 303, 0, 318, 298, 313, 0, 0, 407, 430, 503, 0, 498, 409, 423, 0, 208, 0, 198, 313, 321, 0,
  0, 203, 205, 314, 0, 296, 424, 407, 0, 0, 295, 321, 209, 0, 214, 205, 201, 0, 206, 0, 210, 307,
  342, 0, 200, 0, 200, 202, 0, 199, 296, 309, 0, 0, 293, 315, 411, 0, 386, 0, 205, 213, 307, 0,
  309, 227, 203, 0, 0, 204, 202, 305, 0, 297, 0, 212, 203, 304, 316, 0, 0, 415, 414, 308, 0, 298,
  0, 313, 320, 205, 0, 205, 0, 202, 197, 213, 0, 195, 0, 212, 202, 347, 0, 294]

theorem paths_eq : openPaths subDepth (top 7) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 7) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 31 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 35 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 38 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 47 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 48 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 49 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 52 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 53 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 54 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 56 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 57 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 61 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 62 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 63 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 65 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 66 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 67 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 70 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 71 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 74 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 79 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 81 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 83 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 84 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 85 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 88 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 89 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 92 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 94 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 97 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 98 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 99 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 102 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 103 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 107 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 111 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 112 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 116 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 120 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 124 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 126 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 128 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 131 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 134 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 138 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 143 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 146 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 151 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 153 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 158 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 161 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 163 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 167 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 170 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 176 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 179 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 181 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 185 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 186 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 188 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 189 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 190 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 194 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 196 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 201 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 204 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 205 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 209 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 213 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 218 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 220 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 225 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 229 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 233 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 236 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 239 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 242 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 247 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 251 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 255 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 259 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 263 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 266 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 271 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 275 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 279 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 7) :=
  covered_of_runs (top_valid 7) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part007
