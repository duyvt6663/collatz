import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 70 of 530 (188 runs). -/

namespace Collatz.Floor40.Part070

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 16, 80, 112, 20, 84, 52, 44, 108, 28, 92, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42,
  106, 26, 58, 122, 38, 86, 54, 118, 14, 78, 46, 30, 94, 62, 126, 1, 65, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 27, 91, 59, 123, 7, 71, 103, 15, 79, 47, 111, 31, 95,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  195, 205, 0, 206, 228, 0, 0, 303, 299, 194, 216, 0, 0, 299, 320, 216, 0, 200, 224, 204, 0, 0,
  208, 216, 300, 0, 312, 419, 408, 0, 0, 290, 307, 299, 312, 0, 0, 494, 498, 403, 0, 410, 419, 436,
  0, 0, 310, 298, 228, 0, 218, 302, 298, 0, 0, 307, 322, 395, 0, 431, 299, 305, 0, 0, 198, 200,
  419, 0, 392, 296, 308, 0, 0, 224, 201, 203, 225, 0, 0, 309, 321, 0, 207, 202, 0, 229, 216, 305,
  0, 314, 219, 218, 0, 0, 309, 300, 198, 0, 202, 205, 207, 0, 304, 0, 308, 222, 213, 0, 0, 404,
  417, 297, 0, 309, 207, 200, 0, 0, 302, 302, 212, 218, 0, 0, 191, 213, 302, 0, 304, 327, 333, 0,
  0, 411, 413, 399, 0, 446, 497, 494, 0, 0, 303, 295, 408, 0, 419, 305, 313, 0, 0, 205, 203, 409,
  0, 408, 308, 316, 0, 0, 539, 515, 414, 0, 432, 424, 417, 0, 0, 305, 316, 494, 0, 545, 433, 407,
  0, 0, 634, 628, 490, 0, 489, 404, 410, 0, 0, 320, 309, 420, 0, 441, 520, 527, 0, 0, 305, 304,
  419, 0, 402, 299, 306, 0, 0, 204, 210, 419, 0, 401, 300, 302, 0, 0, 200, 207, 308, 0, 310, 524,
  518, 0, 0, 429, 403, 448, 0, 416, 312, 298, 0, 0, 320, 316, 214, 0, 218, 219, 197, 0, 305, 0,
  308, 227, 218, 0, 0, 417, 425, 314, 0, 302, 221, 202, 0, 0, 311, 309, 203, 213, 0, 305, 0, 318,
  418, 396, 0, 0, 301, 308, 225, 0, 208, 347, 299, 0, 0, 206, 219, 216, 0, 205]

theorem paths_eq : openPaths subDepth (top 70) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 70) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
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
theorem a24 : A 68 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 70 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 75 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 113 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 120 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 134 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 135 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 137 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 138 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 139 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 143 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 146 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 148 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 153 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 155 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 157 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 160 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 161 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 162 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 164 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 165 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 166 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 170 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 171 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 173 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 174 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 175 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 178 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 179 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 180 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 182 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 183 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 184 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 188 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 191 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 192 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 193 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 198 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 200 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 202 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 207 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 209 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 211 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 216 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 219 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 220 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 223 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 224 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 225 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 227 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 229 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 233 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 237 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 247 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 248 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 251 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 256 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 258 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 263 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 265 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 269 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 273 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 281 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 70) :=
  covered_of_runs (top_valid 70) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part070
