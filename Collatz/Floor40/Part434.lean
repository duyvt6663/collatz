import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 434 of 530 (238 runs). -/

namespace Collatz.Floor40.Part434

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49,
  113, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 103, 23, 87, 55, 119, 15,
  47, 111, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  213, 0, 199, 319, 316, 0, 0, 313, 307, 432, 0, 416, 411, 419, 0, 0, 305, 309, 407, 0, 414, 492,
  498, 0, 0, 501, 500, 413, 0, 388, 409, 421, 0, 0, 323, 313, 487, 0, 529, 414, 443, 0, 0, 670,
  587, 483, 0, 514, 206, 209, 0, 0, 309, 318, 222, 204, 0, 0, 207, 207, 314, 0, 307, 314, 315, 0,
  0, 409, 407, 407, 0, 426, 511, 506, 0, 0, 314, 325, 415, 0, 394, 327, 303, 0, 0, 209, 203, 409,
  0, 427, 343, 326, 0, 0, 506, 494, 422, 0, 396, 400, 412, 0, 0, 303, 307, 213, 0, 206, 300, 301,
  0, 0, 329, 302, 426, 0, 412, 491, 511, 0, 0, 591, 604, 519, 0, 491, 417, 410, 0, 0, 501, 514,
  425, 0, 404, 423, 410, 0, 0, 298, 311, 325, 0, 307, 415, 416, 0, 0, 506, 512, 401, 0, 441, 510,
  512, 0, 0, 576, 582, 523, 0, 505, 437, 397, 0, 0, 615, 590, 519, 0, 491, 612, 623, 0, 0, 700,
  690, 503, 0, 512, 611, 600, 0, 0, 513, 500, 439, 0, 425, 198, 206, 0, 0, 318, 304, 304, 0, 307,
  410, 452, 0, 0, 401, 405, 310, 0, 330, 438, 430, 0, 0, 505, 495, 0, 211, 206, 322, 0, 307, 402,
  402, 0, 0, 301, 342, 199, 0, 214, 318, 307, 0, 0, 415, 402, 307, 0, 304, 222, 209, 0, 0, 309,
  315, 510, 0, 505, 472, 405, 0, 0, 408, 420, 309, 0, 300, 313, 329, 0, 0, 431, 422, 531, 0, 494,
  429, 444, 0, 0, 528, 505, 601, 0, 617, 522, 530, 0, 0, 416, 395, 202, 0, 208, 314, 308, 0, 0,
  343, 313, 453, 0, 417, 0, 194, 204, 307, 0, 301, 211, 213, 0, 0, 300, 307, 210, 0, 199, 404, 486,
  0, 0, 319, 309, 310, 0, 332, 417, 398, 0, 0, 505, 511, 407, 0, 423, 204, 209, 0, 0, 309, 316,
  199, 207, 0, 0, 198, 198, 309, 0, 299, 302, 313, 0, 0, 401, 405, 205, 0, 206, 0, 203, 210, 299,
  0, 314, 0, 212, 201]

theorem paths_eq : openPaths subDepth (top 434) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 434) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 20 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 21 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 22 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 25 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 27 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 31 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 35 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 38 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 39 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 40 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 43 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 44 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 45 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 47 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 49 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 53 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 58 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 62 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 64 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 68 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 69 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 71 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 72 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 73 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 76 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 78 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 80 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 82 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 87 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 89 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 91 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 94 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 95 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 96 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 98 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 100 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 104 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 108 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 112 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 114 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 116 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 117 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 118 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 121 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 122 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 123 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 125 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 126 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 127 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 130 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 131 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 132 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 134 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 135 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 136 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 140 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 143 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 145 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 148 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 149 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 150 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 152 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 153 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 154 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 157 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 158 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 159 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 161 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 162 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 163 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 166 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 167 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 168 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 170 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 171 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 172 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 175 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 176 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 177 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 179 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 180 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 181 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 184 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 185 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 186 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 188 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 190 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 194 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 197 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 199 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 202 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 203 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 206 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 208 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 211 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 212 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 215 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 218 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 220 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 224 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 228 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 232 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 233 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 236 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 241 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 243 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 245 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 246 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 247 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 250 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 251 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 254 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 256 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 260 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 261 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 263 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 264 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 265 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 268 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 269 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 270 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 272 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 273 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 274 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 277 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 278 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 281 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 283 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 287 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 290 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 293 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 296 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 301 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 303 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 306 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 307 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 310 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 312 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 315 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 316 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 319 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 320 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 321 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 323 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 325 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 329 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 334 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 338 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 340 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 344 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 347 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 351 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 355 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 357 := forall_lt_chunk a161 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 434) :=
  covered_of_runs (top_valid 434) paths_eq (by decide) (by decide)
    (fun i hi => a162 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part434
