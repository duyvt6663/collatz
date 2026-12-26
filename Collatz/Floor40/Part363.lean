import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 363 of 530 (188 runs). -/

namespace Collatz.Floor40.Part363

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 72, 40, 104, 56, 120, 12, 28, 92, 60, 2, 66, 34, 114, 10, 74, 42, 106, 26, 90, 122, 6,
  70, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 29, 93, 61, 125, 19,
  83, 51, 11, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  198, 0, 205, 0, 226, 208, 296, 0, 312, 297, 0, 308, 319, 291, 0, 0, 414, 403, 0, 310, 314, 213,
  0, 226, 207, 0, 203, 311, 303, 0, 0, 207, 203, 222, 0, 217, 0, 369, 313, 220, 0, 208, 227, 206,
  0, 193, 0, 206, 434, 405, 0, 0, 309, 293, 216, 0, 198, 302, 302, 0, 0, 207, 199, 315, 0, 311, 0,
  211, 213, 208, 0, 216, 306, 306, 0, 211, 0, 240, 210, 228, 0, 0, 313, 303, 315, 0, 334, 404, 394,
  0, 0, 407, 405, 511, 0, 501, 316, 313, 0, 0, 445, 404, 333, 0, 305, 208, 211, 0, 0, 411, 414,
  309, 0, 320, 653, 602, 0, 0, 496, 548, 397, 0, 413, 503, 509, 0, 0, 464, 392, 503, 0, 485, 342,
  307, 0, 0, 413, 413, 309, 0, 318, 205, 224, 0, 0, 425, 409, 310, 0, 297, 315, 307, 0, 0, 408,
  423, 501, 0, 508, 438, 403, 0, 0, 397, 420, 309, 0, 294, 196, 201, 0, 0, 309, 363, 518, 0, 516,
  404, 396, 0, 0, 447, 455, 327, 0, 319, 318, 312, 0, 0, 200, 214, 207, 0, 214, 0, 314, 301, 210,
  0, 220, 420, 391, 0, 0, 299, 330, 311, 313, 0, 0, 198, 218, 204, 0, 203, 0, 215, 221, 215, 202,
  0, 0, 309, 315, 401, 0, 424, 295, 320, 0, 0, 212, 203, 308, 0, 305, 406, 415, 0, 0, 322, 301,
  194, 0, 205, 308, 309, 0, 0, 203, 202, 318, 0, 299, 0, 212, 221, 304, 0, 305, 401, 397, 0, 0,
  319, 299, 239, 0, 237, 405, 423, 0, 0, 495, 503, 340, 0, 300, 404, 422, 0]

theorem paths_eq : openPaths subDepth (top 363) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 363) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 78 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 83 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 86 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 88 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 92 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 93 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 95 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 100 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 101 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 120 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 122 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 123 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 124 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 127 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 128 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 129 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 131 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 132 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 136 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 137 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 140 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 145 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 146 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 149 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 151 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 155 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 156 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 158 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 159 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 160 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 164 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 167 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 172 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 174 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 176 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 177 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 181 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 182 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 185 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 187 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 192 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 197 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 201 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 202 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 206 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 208 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 213 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 218 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 223 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 225 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 227 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 229 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 234 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 237 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 238 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 242 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 246 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 250 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 254 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 258 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 261 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 265 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 267 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 270 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 271 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 274 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 275 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 276 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 279 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 280 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 363) :=
  covered_of_runs (top_valid 363) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part363
