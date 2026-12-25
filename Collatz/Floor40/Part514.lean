import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 514 of 530 (188 runs). -/

namespace Collatz.Floor40.Part514

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  72, 40, 104, 24, 4, 68, 84, 52, 116, 12, 44, 108, 2, 66, 34, 98, 18, 82, 114, 10, 74, 42, 106,
  26, 90, 58, 122, 6, 38, 102, 22, 86, 54, 118, 14, 78, 46, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 31, 95,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  200, 0, 230, 306, 310, 0, 0, 228, 223, 206, 0, 198, 206, 205, 0, 0, 358, 311, 323, 0, 308, 314,
  305, 0, 0, 415, 423, 202, 0, 210, 0, 215, 210, 307, 0, 306, 0, 398, 421, 305, 0, 305, 209, 201,
  0, 0, 318, 297, 205, 0, 204, 302, 300, 0, 217, 0, 213, 302, 319, 0, 0, 408, 398, 320, 0, 291,
  205, 208, 0, 0, 407, 426, 513, 0, 512, 320, 337, 0, 0, 441, 419, 201, 0, 239, 0, 204, 219, 306,
  0, 302, 427, 417, 0, 0, 326, 322, 194, 0, 220, 313, 300, 0, 0, 308, 316, 199, 0, 207, 201, 230,
  0, 226, 0, 199, 328, 316, 0, 0, 427, 403, 521, 0, 500, 446, 429, 0, 0, 416, 410, 302, 0, 305,
  207, 209, 0, 0, 319, 351, 317, 0, 314, 428, 435, 0, 0, 316, 326, 216, 0, 208, 308, 313, 0, 0,
  205, 207, 207, 0, 225, 0, 423, 417, 507, 0, 523, 295, 313, 0, 0, 405, 422, 296, 0, 307, 205, 200,
  0, 0, 422, 397, 328, 0, 311, 597, 589, 0, 0, 509, 509, 414, 0, 435, 514, 504, 0, 0, 403, 416,
  497, 0, 491, 307, 294, 0, 0, 420, 417, 209, 0, 209, 0, 217, 202, 297, 0, 291, 415, 441, 0, 0,
  314, 311, 201, 0, 206, 309, 309, 0, 0, 399, 410, 300, 0, 313, 409, 416, 0, 0, 501, 533, 313, 0,
  308, 434, 408, 0, 0, 307, 317, 211, 0, 208, 309, 332, 0, 0, 206, 198, 408, 0, 411, 301, 320, 0,
  0, 213, 198, 204, 203, 0, 0, 299, 302, 295, 327, 0, 0, 219, 221, 208, 0, 215]

theorem paths_eq : openPaths subDepth (top 514) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 514) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 71 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 72 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 90 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 91 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 95 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 105 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 120 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 123 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 124 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 127 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 128 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 131 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 136 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 138 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 141 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 142 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 146 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 150 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 154 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 158 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 161 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 162 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 164 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 165 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 169 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 170 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 173 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 178 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 179 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 182 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 183 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 184 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 187 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 188 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 189 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 191 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 192 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 193 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 196 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 197 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 213 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 216 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 217 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 221 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 225 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 229 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 230 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 235 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 238 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 239 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 240 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 243 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 244 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 248 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 252 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 256 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 258 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 262 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 267 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 272 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 274 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 279 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 514) :=
  covered_of_runs (top_valid 514) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part514
