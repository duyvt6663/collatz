import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 96 of 530 (188 runs). -/

namespace Collatz.Floor40.Part096

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 72, 104, 56, 36, 100, 20, 84, 116, 12, 76, 44, 2, 66, 34, 98, 18, 50, 114, 10, 74, 42, 106,
  26, 90, 58, 122, 6, 70, 38, 22, 86, 54, 118, 78, 46, 110, 30, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  67, 35, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 191, 236, 313, 0, 301, 0, 205, 213, 0, 217, 205, 215, 0, 191, 333, 297, 0, 0, 418, 466, 310,
  0, 308, 0, 306, 305, 314, 0, 342, 230, 236, 0, 0, 214, 207, 0, 329, 322, 211, 0, 212, 402, 410,
  0, 0, 317, 308, 207, 0, 210, 0, 221, 249, 324, 0, 321, 223, 214, 0, 0, 296, 306, 303, 0, 318,
  410, 408, 0, 0, 410, 410, 308, 0, 297, 423, 411, 0, 0, 489, 511, 301, 0, 300, 195, 208, 0, 0,
  207, 199, 335, 301, 0, 0, 204, 226, 412, 0, 417, 310, 300, 0, 198, 0, 205, 324, 310, 0, 0, 201,
  216, 201, 0, 221, 421, 400, 0, 0, 506, 499, 299, 0, 334, 423, 411, 0, 0, 302, 305, 208, 0, 205,
  412, 413, 0, 0, 307, 330, 202, 0, 195, 304, 310, 0, 0, 311, 312, 402, 0, 405, 0, 218, 233, 306,
  0, 303, 209, 215, 0, 0, 409, 394, 329, 0, 303, 400, 406, 0, 0, 530, 529, 315, 0, 311, 421, 409,
  0, 0, 309, 346, 211, 0, 208, 493, 492, 0, 0, 411, 403, 592, 0, 617, 514, 501, 0, 0, 395, 416,
  309, 0, 299, 430, 415, 0, 0, 504, 515, 306, 0, 307, 209, 207, 0, 0, 215, 205, 301, 297, 0, 0,
  214, 202, 398, 0, 430, 304, 314, 0, 0, 507, 513, 401, 0, 437, 414, 401, 0, 0, 319, 312, 220, 0,
  204, 303, 318, 0, 0, 304, 316, 415, 0, 407, 316, 304, 0, 0, 410, 399, 314, 0, 309, 205, 206, 0,
  0, 302, 300, 209, 0, 219, 196, 197, 0, 0, 201, 218, 304, 0, 310, 225, 207, 0]

theorem paths_eq : openPaths subDepth (top 96) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 96) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 90 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 105 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 113 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 124 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 128 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 132 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 133 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 141 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 145 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 147 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 152 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 155 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 160 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 161 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 164 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 166 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 169 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 170 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 171 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 174 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 175 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 179 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 183 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 184 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 187 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 188 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 189 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 191 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 192 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 193 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 196 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 197 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 200 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 202 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 205 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 206 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 207 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 210 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 215 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 217 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 222 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 224 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 226 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 231 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 234 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 235 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 239 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 243 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 249 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 260 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 265 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 267 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 271 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 96) :=
  covered_of_runs (top_valid 96) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part096
