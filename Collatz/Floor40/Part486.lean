import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 486 of 530 (238 runs). -/

namespace Collatz.Floor40.Part486

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 20, 84, 52, 116, 12, 76,
  44, 108, 28, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 106, 58, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31,
  95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 199, 204, 324, 0, 311, 309, 313, 0, 0, 419, 413, 426, 0, 422, 299, 327, 0, 0, 420, 400, 492,
  0, 521, 488, 519, 0, 0, 410, 433, 420, 0, 409, 317, 298, 0, 0, 521, 506, 430, 0, 413, 579, 592,
  0, 0, 513, 501, 221, 0, 200, 318, 323, 0, 213, 214, 0, 0, 310, 311, 306, 0, 302, 419, 417, 0, 0,
  407, 432, 508, 0, 518, 310, 320, 0, 0, 426, 436, 312, 0, 311, 212, 218, 0, 0, 423, 416, 322, 0,
  300, 0, 209, 209, 302, 0, 310, 212, 214, 0, 0, 305, 325, 421, 0, 405, 302, 326, 0, 0, 205, 218,
  210, 0, 203, 307, 314, 0, 208, 0, 208, 224, 0, 216, 0, 418, 405, 327, 0, 300, 203, 207, 0, 0,
  316, 313, 505, 0, 518, 407, 410, 0, 0, 412, 412, 313, 0, 303, 320, 316, 0, 0, 200, 208, 213, 0,
  197, 0, 308, 345, 203, 0, 203, 395, 408, 0, 0, 325, 299, 514, 0, 516, 409, 419, 0, 0, 403, 394,
  322, 0, 329, 503, 515, 0, 0, 410, 402, 599, 0, 635, 498, 518, 0, 0, 584, 621, 691, 0, 710, 521,
  513, 0, 0, 617, 610, 503, 0, 512, 409, 424, 0, 0, 606, 587, 510, 0, 511, 540, 522, 0, 0, 398,
  420, 608, 0, 614, 496, 506, 0, 0, 408, 442, 313, 0, 322, 425, 433, 0, 0, 525, 488, 327, 0, 308,
  408, 476, 0, 0, 306, 327, 209, 0, 209, 450, 412, 0, 0, 526, 523, 319, 0, 315, 417, 435, 0, 0,
  423, 416, 295, 0, 310, 442, 426, 0, 0, 499, 477, 597, 0, 583, 491, 494, 0, 0, 431, 436, 491, 0,
  527, 412, 439, 0, 0, 490, 521, 303, 0, 305, 425, 435, 0, 0, 299, 306, 211, 0, 213, 404, 412, 0,
  0, 306, 335, 295, 0, 314, 395, 433, 0, 0, 517, 522, 401, 0, 403, 398, 419, 0, 0, 302, 312, 195,
  0, 212, 302, 304, 0, 0, 313, 309, 418, 0, 410, 323, 302, 0, 0, 194, 213, 295, 0, 309, 197, 195,
  0, 0, 202, 209]

theorem paths_eq : openPaths subDepth (top 486) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 486) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 20 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 21 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 23 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 30 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 32 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 34 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 37 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 38 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 39 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 41 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 42 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 43 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 46 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 47 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 50 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 52 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 58 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 60 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 63 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 64 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 67 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 68 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 69 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 71 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 72 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 76 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 77 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 80 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 85 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 86 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 89 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 93 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 96 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 101 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 104 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 106 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 111 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 115 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 120 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 124 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 125 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 128 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 133 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 135 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 137 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 138 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 139 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 142 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 143 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 146 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 148 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 153 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 158 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 162 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 163 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 168 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 170 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 171 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 172 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 175 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 177 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 180 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 181 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 184 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 185 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 186 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 188 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 189 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 190 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 193 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 194 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 195 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 197 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 198 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 199 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 202 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 203 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 204 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 206 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 207 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 208 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 211 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 212 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 213 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 215 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 216 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 217 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 220 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 221 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 222 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 224 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 225 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 226 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 229 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 230 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 233 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 235 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 238 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 239 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 240 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 243 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 244 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 248 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 252 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 253 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 256 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 257 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 258 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 261 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 262 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 265 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 266 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 269 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 271 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 274 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 275 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 276 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 278 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 279 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 280 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 283 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 284 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 285 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 287 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 288 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 289 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 292 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 293 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 294 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 297 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 298 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 302 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 306 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 307 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 311 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 314 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 316 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 319 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 320 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 321 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 323 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 324 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 325 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 329 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 333 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 337 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 339 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 341 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 343 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 348 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 351 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 356 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 357 := forall_lt_chunk a163 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 486) :=
  covered_of_runs (top_valid 486) paths_eq (by decide) (by decide)
    (fun i hi => a164 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part486
