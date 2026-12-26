import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 48 of 530 (238 runs). -/

namespace Collatz.Floor40.Part048

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 37, 101, 21, 85, 53, 117, 13, 77, 45, 125, 3, 67, 35, 99, 19,
  83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 302, 295, 406, 0, 403, 486, 504, 0, 0, 424, 400, 439, 0, 430, 312, 296, 0, 0, 208, 208, 308,
  0, 322, 433, 411, 0, 0, 530, 507, 526, 0, 569, 613, 591, 0, 0, 302, 318, 428, 0, 418, 526, 503,
  0, 0, 413, 465, 398, 0, 417, 526, 517, 0, 0, 300, 307, 407, 0, 409, 423, 428, 0, 0, 522, 494,
  490, 0, 518, 595, 633, 0, 0, 697, 725, 597, 0, 634, 594, 579, 0, 0, 528, 504, 410, 0, 418, 494,
  510, 0, 0, 499, 495, 619, 0, 619, 220, 228, 0, 209, 0, 205, 299, 326, 0, 0, 423, 424, 307, 0,
  309, 206, 201, 0, 0, 322, 302, 401, 0, 400, 315, 336, 0, 0, 403, 424, 501, 0, 496, 312, 304, 0,
  0, 408, 430, 296, 0, 300, 206, 217, 0, 0, 303, 295, 415, 0, 391, 526, 533, 0, 0, 458, 411, 530,
  0, 500, 601, 620, 0, 0, 504, 492, 404, 0, 423, 532, 559, 0, 0, 391, 430, 409, 0, 419, 309, 316,
  0, 0, 205, 231, 312, 0, 305, 335, 298, 0, 0, 408, 423, 401, 0, 405, 296, 313, 0, 0, 205, 205,
  337, 0, 313, 206, 196, 0, 0, 309, 324, 213, 218, 0, 0, 315, 293, 418, 0, 416, 319, 323, 0, 0,
  210, 200, 417, 0, 419, 490, 495, 0, 0, 322, 318, 441, 0, 413, 206, 208, 0, 220, 0, 211, 315, 306,
  0, 0, 416, 433, 322, 0, 314, 203, 220, 0, 0, 306, 348, 302, 0, 306, 207, 215, 0, 0, 226, 208,
  204, 205, 0, 0, 316, 298, 223, 0, 205, 407, 418, 0, 0, 324, 320, 313, 0, 312, 408, 417, 0, 0,
  507, 495, 397, 0, 416, 436, 416, 0, 0, 520, 511, 297, 0, 305, 442, 418, 0, 0, 452, 410, 523, 0,
  496, 503, 516, 0, 0, 619, 624, 300, 0, 319, 204, 210, 0, 328, 295, 0, 0, 209, 216, 441, 0, 427,
  301, 311, 0, 0, 530, 539, 397, 0, 421, 418, 417, 0, 0, 310, 322, 214, 0, 233, 303, 293, 0, 0,
  309, 305, 408, 0, 407]

theorem paths_eq : openPaths subDepth (top 48) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 48) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 6 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 10 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 12 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 14 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 16 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 21 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 24 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 25 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 28 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 29 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 30 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 32 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 33 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 34 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 37 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 39 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 41 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 42 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 43 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 46 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 47 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 48 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 50 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 51 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 52 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 55 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 57 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 59 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 60 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 61 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 64 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 65 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 66 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 68 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 69 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 70 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 73 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 74 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 75 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 77 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 78 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 79 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 82 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 83 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 84 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 86 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 87 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 88 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 91 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 92 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 93 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 95 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 96 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 101 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 103 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 107 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 110 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 115 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 117 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 119 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 121 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 125 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 126 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 128 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 129 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 133 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 134 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 137 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 142 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 144 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 146 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 147 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 148 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 151 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 152 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 153 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 155 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 156 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 157 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 160 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 161 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 162 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 164 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 165 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 166 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 169 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 170 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 171 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 173 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 175 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 180 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 183 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 187 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 188 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 189 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 191 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 193 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 198 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 201 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 206 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 211 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 213 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 215 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 217 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 222 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 224 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 225 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 226 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 229 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 231 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 233 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 235 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 240 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 244 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 245 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 248 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 253 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 255 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 258 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 263 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 268 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 270 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 273 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 274 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 278 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 281 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 283 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 286 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 287 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 288 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 290 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 291 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 292 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 295 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 296 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 297 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 300 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 301 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 304 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 305 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 306 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 308 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 309 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 310 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 313 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 314 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 315 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 318 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 322 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 327 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 329 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 331 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 334 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 335 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 336 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 338 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 339 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 340 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 344 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 348 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 352 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 354 := forall_lt_chunk a165 (by decide +kernel)
theorem a167 : A 356 := forall_lt_chunk a166 (by decide +kernel)
theorem a168 : A 357 := forall_lt_chunk a167 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 48) :=
  covered_of_runs (top_valid 48) paths_eq (by decide) (by decide)
    (fun i hi => a168 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part048
