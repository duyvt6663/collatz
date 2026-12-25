import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 529 of 530 (512 runs). -/

namespace Collatz.Floor40.Part529

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58,
  122, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81,
  49, 113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29,
  93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103,
  23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 2 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  342, 341, 0, 0, 347, 338, 292, 302, 287, 286, 0, 0, 0, 0, 248, 232, 241, 251, 295, 291, 0, 0,
  289, 307, 231, 248, 263, 252, 0, 0, 0, 0, 300, 289, 318, 294, 176, 181, 0, 0, 184, 190, 235, 228,
  240, 260, 0, 0, 0, 0, 212, 178, 194, 189, 132, 136, 0, 0, 135, 151, 270, 233, 268, 253, 0, 0, 0,
  0, 182, 177, 193, 184, 186, 182, 0, 0, 179, 189, 249, 257, 257, 241, 0, 0, 0, 0, 283, 295, 295,
  307, 250, 247, 0, 0, 256, 231, 307, 283, 290, 324, 0, 0, 0, 0, 353, 360, 351, 355, 411, 403, 0,
  0, 409, 397, 361, 363, 382, 334, 0, 0, 0, 0, 349, 338, 343, 327, 303, 293, 0, 0, 309, 292, 251,
  252, 247, 251, 0, 0, 0, 0, 307, 283, 313, 325, 341, 329, 0, 0, 338, 343, 298, 282, 310, 326, 0,
  0, 0, 0, 267, 256, 261, 256, 302, 295, 0, 0, 293, 292, 248, 230, 245, 262, 0, 0, 0, 0, 299, 295,
  292, 298, 184, 188, 0, 0, 188, 192, 256, 235, 259, 244, 0, 0, 0, 0, 251, 246, 236, 244, 194, 177,
  0, 0, 179, 177, 242, 244, 238, 254, 0, 0, 0, 0, 304, 323, 299, 280, 353, 351, 0, 0, 363, 344,
  286, 302, 311, 296, 0, 0, 0, 0, 238, 234, 266, 239, 304, 281, 0, 0, 306, 287, 303, 311, 283, 293,
  0, 0, 0, 0, 342, 336, 344, 343, 430, 419, 0, 0, 402, 414, 346, 336, 357, 329, 0, 0, 0, 0, 337,
  389, 341, 370, 295, 296, 0, 0, 292, 295, 240, 244, 256, 252, 0, 0, 0, 0, 291, 285, 323, 291, 421,
  377, 0, 0, 377, 398, 335, 356, 352, 348, 0, 0, 0, 0, 358, 330, 325, 373, 300, 287, 0, 0, 300,
  292, 425, 437, 395, 408, 0, 0, 0, 0, 334, 343, 350, 368, 442, 428, 0, 0, 452, 454, 427, 380, 390,
  408, 0, 0, 0, 0, 290, 307, 295, 306, 358, 333, 0, 0, 338, 343, 388, 400, 399, 387, 0, 0, 0, 0,
  351, 340, 337, 350, 349, 340, 0, 0, 341, 343, 305, 286, 288, 303, 0, 0, 0, 0, 273, 250, 243, 228,
  282, 276, 0, 0, 298, 297, 247, 258, 250, 260, 0, 0, 0, 0, 293, 292, 306, 305, 308, 296, 0, 0,
  286, 288, 337, 405, 333, 361, 0, 0, 0, 0, 338, 358, 363, 340, 283, 299, 0, 0, 299, 300, 350, 346,
  351, 342, 0, 0, 0, 0, 389, 396, 401, 413, 351, 360, 0, 0, 349, 342, 413, 420, 388, 394, 0, 0, 0,
  0, 298, 310, 289, 288, 369, 350, 0, 0, 336, 338, 359, 351, 361, 364, 0, 0, 0, 0, 413, 387, 410,
  406, 391, 393, 0, 0, 418, 422, 467, 434, 452, 457, 0, 0, 0, 0, 205, 187, 199, 185, 246, 242, 0,
  0, 238, 239, 291, 300, 289, 287, 0, 0, 0, 0, 241, 236, 254, 228, 291, 287, 0, 0, 290, 312, 335,
  351, 354, 349, 0, 0, 0, 0, 291, 290, 291, 290, 241, 250, 0, 0, 256, 239, 356, 355, 347, 348, 0,
  0, 0, 0, 290, 302, 306, 292, 347, 373, 0, 0, 341, 343, 377, 417, 415, 395, 0, 0, 0, 0, 291, 307,
  278, 292, 340, 343, 0, 0, 353, 339, 332, 304, 292, 291, 0, 0, 0, 0, 239, 251, 271, 256, 254, 234,
  0, 0, 239, 251, 297, 297, 297, 316, 0, 0, 0, 0, 292, 286, 285, 291, 347, 353, 0, 0, 343, 359,
  346, 353, 354, 343, 0, 0, 0, 0, 286, 284, 300, 280, 341, 380, 0, 0, 379, 355, 400, 401, 412, 397,
  0, 0, 0, 0, 349, 352, 360, 359, 433, 412, 0, 0, 401, 399, 301, 286, 288, 286, 0, 0, 0, 0, 376,
  377, 334, 353, 336, 340, 0, 0, 329, 353, 424, 386, 420, 422, 0, 0, 0, 0, 408, 411, 390, 404, 451,
  440, 0, 0, 431, 474, 404, 402, 414, 408, 0, 0, 0, 0, 348, 367, 355, 357, 444, 457, 0, 0, 450,
  435, 407, 425, 403, 383, 0, 0, 0, 0, 350, 338, 338, 362, 287, 292, 0, 0, 291, 312, 326, 338, 370,
  363, 0, 0, 0, 0, 426, 388, 419, 402, 356, 346, 0, 0, 330, 344, 406, 388, 395, 398, 0, 0, 0, 0,
  392, 402, 396, 406, 451, 465, 0, 0, 434, 445, 445, 447, 435, 441, 0, 0, 0, 0, 406, 400, 405, 394,
  438, 478, 0, 0, 455, 457, 493, 500, 493, 494, 0, 0]

theorem paths_eq : openPaths subDepth (top 529) = paths := by decide +kernel

theorem paths_len : paths.length = 128 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 22 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 22 2 subDepth (top 529) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 60 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 63 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 70 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 76 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 79 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 86 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 88 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 90 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 95 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 97 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 99 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 105 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 107 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 109 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 112 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 113 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 115 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 117 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 123 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 125 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 127 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 131 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 134 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 140 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 142 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 144 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 148 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 150 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 152 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 158 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 161 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 163 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 167 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 170 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 176 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 178 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 181 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 186 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 189 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 196 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 199 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 205 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 212 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 214 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 216 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 220 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 222 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 224 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 230 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 233 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 235 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 239 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 241 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 243 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 249 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 251 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 253 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 256 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 257 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 259 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 261 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 267 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 269 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 271 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 275 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 278 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 285 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 287 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 289 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 293 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 295 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 297 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 303 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 305 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 307 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 311 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 313 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 314 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 315 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 321 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 323 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 324 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 325 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 328 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 329 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 330 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 331 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 333 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 339 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 341 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 343 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 347 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 349 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 351 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 357 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 359 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 361 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 365 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 367 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 369 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 375 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 378 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 382 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 384 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 387 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 393 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 395 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 397 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 401 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 403 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 405 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 411 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 413 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 415 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 419 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 421 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 423 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 429 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 431 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 433 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 437 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 439 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 440 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 446 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 448 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 450 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 454 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 456 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 458 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 464 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 466 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 467 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 469 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 472 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 473 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 474 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 475 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 476 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 477 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 483 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 486 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 491 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 493 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 495 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 502 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 505 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 509 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 511 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 513 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 519 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 521 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 526 := forall_lt_chunk a165 (by decide +kernel)
theorem a167 : A 528 := forall_lt_chunk a166 (by decide +kernel)
theorem a168 : A 530 := forall_lt_chunk a167 (by decide +kernel)
theorem a169 : A 536 := forall_lt_chunk a168 (by decide +kernel)
theorem a170 : A 538 := forall_lt_chunk a169 (by decide +kernel)
theorem a171 : A 540 := forall_lt_chunk a170 (by decide +kernel)
theorem a172 : A 544 := forall_lt_chunk a171 (by decide +kernel)
theorem a173 : A 546 := forall_lt_chunk a172 (by decide +kernel)
theorem a174 : A 548 := forall_lt_chunk a173 (by decide +kernel)
theorem a175 : A 549 := forall_lt_chunk a174 (by decide +kernel)
theorem a176 : A 555 := forall_lt_chunk a175 (by decide +kernel)
theorem a177 : A 557 := forall_lt_chunk a176 (by decide +kernel)
theorem a178 : A 559 := forall_lt_chunk a177 (by decide +kernel)
theorem a179 : A 563 := forall_lt_chunk a178 (by decide +kernel)
theorem a180 : A 565 := forall_lt_chunk a179 (by decide +kernel)
theorem a181 : A 567 := forall_lt_chunk a180 (by decide +kernel)
theorem a182 : A 574 := forall_lt_chunk a181 (by decide +kernel)
theorem a183 : A 577 := forall_lt_chunk a182 (by decide +kernel)
theorem a184 : A 582 := forall_lt_chunk a183 (by decide +kernel)
theorem a185 : A 584 := forall_lt_chunk a184 (by decide +kernel)
theorem a186 : A 590 := forall_lt_chunk a185 (by decide +kernel)
theorem a187 : A 592 := forall_lt_chunk a186 (by decide +kernel)
theorem a188 : A 594 := forall_lt_chunk a187 (by decide +kernel)
theorem a189 : A 598 := forall_lt_chunk a188 (by decide +kernel)
theorem a190 : A 600 := forall_lt_chunk a189 (by decide +kernel)
theorem a191 : A 602 := forall_lt_chunk a190 (by decide +kernel)
theorem a192 : A 608 := forall_lt_chunk a191 (by decide +kernel)
theorem a193 : A 610 := forall_lt_chunk a192 (by decide +kernel)
theorem a194 : A 612 := forall_lt_chunk a193 (by decide +kernel)
theorem a195 : A 616 := forall_lt_chunk a194 (by decide +kernel)
theorem a196 : A 618 := forall_lt_chunk a195 (by decide +kernel)
theorem a197 : A 619 := forall_lt_chunk a196 (by decide +kernel)
theorem a198 : A 620 := forall_lt_chunk a197 (by decide +kernel)
theorem a199 : A 621 := forall_lt_chunk a198 (by decide +kernel)
theorem a200 : A 627 := forall_lt_chunk a199 (by decide +kernel)
theorem a201 : A 629 := forall_lt_chunk a200 (by decide +kernel)
theorem a202 : A 631 := forall_lt_chunk a201 (by decide +kernel)
theorem a203 : A 634 := forall_lt_chunk a202 (by decide +kernel)
theorem a204 : A 636 := forall_lt_chunk a203 (by decide +kernel)
theorem a205 : A 638 := forall_lt_chunk a204 (by decide +kernel)
theorem a206 : A 644 := forall_lt_chunk a205 (by decide +kernel)
theorem a207 : A 646 := forall_lt_chunk a206 (by decide +kernel)
theorem a208 : A 648 := forall_lt_chunk a207 (by decide +kernel)
theorem a209 : A 652 := forall_lt_chunk a208 (by decide +kernel)
theorem a210 : A 654 := forall_lt_chunk a209 (by decide +kernel)
theorem a211 : A 655 := forall_lt_chunk a210 (by decide +kernel)
theorem a212 : A 656 := forall_lt_chunk a211 (by decide +kernel)
theorem a213 : A 657 := forall_lt_chunk a212 (by decide +kernel)
theorem a214 : A 662 := forall_lt_chunk a213 (by decide +kernel)
theorem a215 : A 663 := forall_lt_chunk a214 (by decide +kernel)
theorem a216 : A 664 := forall_lt_chunk a215 (by decide +kernel)
theorem a217 : A 666 := forall_lt_chunk a216 (by decide +kernel)
theorem a218 : A 667 := forall_lt_chunk a217 (by decide +kernel)
theorem a219 : A 670 := forall_lt_chunk a218 (by decide +kernel)
theorem a220 : A 671 := forall_lt_chunk a219 (by decide +kernel)
theorem a221 : A 672 := forall_lt_chunk a220 (by decide +kernel)
theorem a222 : A 673 := forall_lt_chunk a221 (by decide +kernel)
theorem a223 : A 674 := forall_lt_chunk a222 (by decide +kernel)
theorem a224 : A 675 := forall_lt_chunk a223 (by decide +kernel)
theorem a225 : A 681 := forall_lt_chunk a224 (by decide +kernel)
theorem a226 : A 683 := forall_lt_chunk a225 (by decide +kernel)
theorem a227 : A 684 := forall_lt_chunk a226 (by decide +kernel)
theorem a228 : A 685 := forall_lt_chunk a227 (by decide +kernel)
theorem a229 : A 688 := forall_lt_chunk a228 (by decide +kernel)
theorem a230 : A 689 := forall_lt_chunk a229 (by decide +kernel)
theorem a231 : A 690 := forall_lt_chunk a230 (by decide +kernel)
theorem a232 : A 691 := forall_lt_chunk a231 (by decide +kernel)
theorem a233 : A 692 := forall_lt_chunk a232 (by decide +kernel)
theorem a234 : A 698 := forall_lt_chunk a233 (by decide +kernel)
theorem a235 : A 700 := forall_lt_chunk a234 (by decide +kernel)
theorem a236 : A 702 := forall_lt_chunk a235 (by decide +kernel)
theorem a237 : A 706 := forall_lt_chunk a236 (by decide +kernel)
theorem a238 : A 708 := forall_lt_chunk a237 (by decide +kernel)
theorem a239 : A 710 := forall_lt_chunk a238 (by decide +kernel)
theorem a240 : A 716 := forall_lt_chunk a239 (by decide +kernel)
theorem a241 : A 717 := forall_lt_chunk a240 (by decide +kernel)
theorem a242 : A 718 := forall_lt_chunk a241 (by decide +kernel)
theorem a243 : A 719 := forall_lt_chunk a242 (by decide +kernel)
theorem a244 : A 721 := forall_lt_chunk a243 (by decide +kernel)
theorem a245 : A 725 := forall_lt_chunk a244 (by decide +kernel)
theorem a246 : A 727 := forall_lt_chunk a245 (by decide +kernel)
theorem a247 : A 729 := forall_lt_chunk a246 (by decide +kernel)
theorem a248 : A 735 := forall_lt_chunk a247 (by decide +kernel)
theorem a249 : A 737 := forall_lt_chunk a248 (by decide +kernel)
theorem a250 : A 738 := forall_lt_chunk a249 (by decide +kernel)
theorem a251 : A 739 := forall_lt_chunk a250 (by decide +kernel)
theorem a252 : A 742 := forall_lt_chunk a251 (by decide +kernel)
theorem a253 : A 743 := forall_lt_chunk a252 (by decide +kernel)
theorem a254 : A 744 := forall_lt_chunk a253 (by decide +kernel)
theorem a255 : A 745 := forall_lt_chunk a254 (by decide +kernel)
theorem a256 : A 746 := forall_lt_chunk a255 (by decide +kernel)
theorem a257 : A 747 := forall_lt_chunk a256 (by decide +kernel)
theorem a258 : A 752 := forall_lt_chunk a257 (by decide +kernel)
theorem a259 : A 753 := forall_lt_chunk a258 (by decide +kernel)
theorem a260 : A 754 := forall_lt_chunk a259 (by decide +kernel)
theorem a261 : A 756 := forall_lt_chunk a260 (by decide +kernel)
theorem a262 : A 757 := forall_lt_chunk a261 (by decide +kernel)
theorem a263 : A 760 := forall_lt_chunk a262 (by decide +kernel)
theorem a264 : A 761 := forall_lt_chunk a263 (by decide +kernel)
theorem a265 : A 762 := forall_lt_chunk a264 (by decide +kernel)
theorem a266 : A 763 := forall_lt_chunk a265 (by decide +kernel)
theorem a267 : A 764 := forall_lt_chunk a266 (by decide +kernel)
theorem a268 : A 765 := forall_lt_chunk a267 (by decide +kernel)
theorem a269 : A 768 := forall_lt_chunk a268 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 529) :=
  covered_of_runs (top_valid 529) paths_eq (by decide) (by decide)
    (fun i hi => a269 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part529
