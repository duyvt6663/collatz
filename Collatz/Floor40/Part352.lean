import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 352 of 530 (188 runs). -/

namespace Collatz.Floor40.Part352

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 80, 48, 8, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 116, 12, 76, 44, 108, 28, 92,
  60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 9, 25, 89, 57, 69, 37, 101, 53, 117, 29, 93, 125, 3, 67,
  99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 119, 111, 31, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  308, 301, 0, 0, 213, 202, 208, 0, 212, 0, 206, 214, 206, 197, 0, 0, 306, 339, 414, 0, 422, 312,
  293, 0, 0, 219, 210, 305, 0, 310, 396, 395, 0, 0, 300, 300, 210, 0, 207, 307, 303, 0, 0, 205,
  201, 306, 0, 308, 0, 206, 224, 303, 0, 308, 429, 419, 0, 0, 305, 298, 221, 0, 211, 411, 406, 0,
  0, 504, 526, 306, 0, 316, 398, 404, 0, 0, 413, 413, 324, 0, 314, 199, 196, 0, 0, 295, 308, 525,
  0, 524, 435, 400, 0, 0, 439, 409, 318, 0, 313, 310, 308, 0, 0, 211, 201, 206, 0, 222, 0, 310,
  343, 203, 0, 222, 401, 439, 0, 0, 316, 298, 319, 0, 314, 220, 203, 0, 0, 424, 408, 314, 0, 301,
  308, 300, 0, 0, 420, 463, 501, 0, 485, 422, 403, 0, 0, 411, 421, 513, 0, 504, 301, 314, 0, 0,
  419, 420, 395, 0, 413, 517, 503, 0, 0, 513, 493, 590, 0, 591, 203, 0, 211, 289, 315, 0, 0, 211,
  211, 206, 0, 216, 316, 0, 303, 306, 315, 0, 0, 410, 433, 0, 326, 314, 197, 0, 213, 0, 218, 213,
  303, 0, 320, 0, 200, 219, 207, 0, 209, 326, 309, 0, 212, 0, 194, 193, 202, 0, 0, 298, 315, 298,
  0, 306, 417, 421, 0, 0, 434, 406, 507, 0, 515, 321, 311, 0, 0, 433, 408, 312, 0, 306, 215, 196,
  0, 0, 409, 420, 307, 0, 311, 394, 406, 0, 0, 319, 312, 232, 0, 212, 304, 307, 0, 0, 233, 212,
  305, 0, 307, 0, 211, 208, 207, 0, 210, 208, 207, 0, 210, 0, 204, 294, 295, 0]

theorem paths_eq : openPaths subDepth (top 352) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 352) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 72 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 91 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 94 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 95 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 98 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 100 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 105 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 110 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 114 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 115 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 119 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 122 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 127 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 128 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 131 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 133 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 138 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 140 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 141 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 142 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 145 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 146 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 147 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 149 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 150 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 154 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 155 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 156 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 158 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 159 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 160 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 163 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 164 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 165 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 170 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 177 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 182 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 184 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 188 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 196 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 200 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 204 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 208 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 213 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 218 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 221 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 223 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 226 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 228 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 231 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 235 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 236 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 239 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 244 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 245 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 248 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 250 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 254 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 258 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 262 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 270 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 274 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 279 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 352) :=
  covered_of_runs (top_valid 352) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part352
