import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 151 of 530 (188 runs). -/

namespace Collatz.Floor40.Part151

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 8, 72, 40, 104, 24, 88, 120, 4, 68, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92, 60,
  124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 9, 73, 41, 121, 37, 101, 21, 85, 53, 13, 77, 109, 3, 67,
  35, 99, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 103, 23, 87, 55, 119, 15, 47, 111,
  95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 302, 310, 199, 0, 204, 218, 211, 0, 409, 407, 0, 0, 315, 306, 209, 0, 210, 311, 315, 0, 0,
  209, 223, 296, 0, 309, 0, 197, 203, 193, 0, 205, 306, 295, 0, 204, 0, 213, 208, 199, 0, 0, 301,
  311, 313, 0, 310, 418, 420, 0, 0, 399, 431, 520, 0, 493, 316, 297, 0, 0, 418, 411, 316, 0, 306,
  231, 199, 0, 0, 408, 423, 332, 0, 303, 504, 507, 0, 0, 438, 407, 401, 0, 406, 303, 333, 0, 0,
  198, 211, 305, 0, 312, 310, 301, 0, 0, 405, 406, 305, 0, 316, 222, 204, 0, 0, 413, 415, 318, 0,
  293, 208, 205, 0, 206, 0, 215, 298, 318, 0, 0, 315, 327, 398, 0, 415, 526, 511, 0, 0, 431, 430,
  428, 0, 404, 330, 313, 0, 0, 214, 207, 321, 0, 307, 414, 419, 0, 0, 512, 499, 502, 0, 504, 581,
  596, 0, 0, 307, 323, 423, 0, 426, 501, 503, 0, 0, 405, 418, 0, 320, 306, 200, 0, 195, 216, 204,
  0, 207, 0, 199, 318, 0, 299, 200, 210, 0, 0, 307, 306, 396, 0, 410, 309, 323, 0, 238, 0, 207,
  299, 288, 0, 203, 0, 213, 0, 198, 225, 307, 0, 316, 321, 304, 0, 0, 425, 410, 218, 210, 0, 0,
  284, 298, 197, 0, 204, 315, 322, 0, 0, 205, 207, 427, 0, 399, 299, 314, 0, 0, 314, 300, 403, 0,
  423, 490, 521, 0, 0, 427, 405, 205, 0, 199, 326, 310, 0, 216, 0, 207, 204, 219, 0, 0, 312, 312,
  309, 0, 299, 409, 420, 0, 0, 209, 221, 208, 213, 0, 0, 299, 329, 203, 218, 0]

theorem paths_eq : openPaths subDepth (top 151) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 151) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 56 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 57 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 61 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 65 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 79 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 80 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 81 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 83 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 85 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 90 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 93 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 97 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 98 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 106 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 107 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 110 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 114 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 118 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 122 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 125 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 126 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 127 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 130 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 131 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 132 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 134 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 136 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 141 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 144 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 145 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 148 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 149 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 150 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 152 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 153 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 154 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 157 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 159 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 161 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 166 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 170 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 174 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 182 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 189 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 191 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 193 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 198 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 207 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 210 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 215 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 217 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 222 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 226 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 231 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 233 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 235 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 239 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 242 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 243 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 244 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 248 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 258 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 263 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 268 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 277 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 151) :=
  covered_of_runs (top_valid 151) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part151
