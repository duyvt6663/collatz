import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 169 of 530 (238 runs). -/

namespace Collatz.Floor40.Part169

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58,
  122, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 113,
  105, 25, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 93, 61, 125, 3, 67, 35, 99,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31,
  95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  425, 417, 0, 0, 501, 496, 494, 0, 519, 604, 591, 0, 0, 298, 315, 394, 0, 410, 491, 528, 0, 0,
  427, 403, 408, 0, 414, 487, 515, 0, 0, 499, 505, 615, 0, 604, 586, 602, 0, 0, 537, 505, 597, 0,
  618, 722, 745, 0, 0, 300, 330, 410, 0, 411, 518, 526, 0, 0, 416, 397, 555, 0, 537, 601, 613, 0,
  0, 512, 510, 406, 0, 397, 495, 496, 0, 0, 406, 405, 413, 0, 405, 304, 304, 0, 0, 207, 204, 329,
  0, 306, 307, 310, 0, 0, 423, 409, 513, 0, 488, 607, 629, 0, 0, 530, 531, 427, 0, 416, 540, 531,
  0, 0, 405, 407, 417, 0, 406, 306, 313, 0, 0, 217, 195, 299, 0, 306, 310, 297, 0, 0, 433, 424,
  397, 0, 424, 313, 313, 0, 0, 406, 411, 505, 0, 532, 303, 312, 0, 0, 424, 445, 307, 0, 329, 225,
  206, 0, 0, 410, 423, 490, 0, 502, 313, 298, 0, 0, 404, 432, 201, 0, 221, 313, 296, 0, 203, 0,
  199, 208, 205, 0, 0, 315, 313, 316, 0, 305, 440, 407, 0, 0, 411, 409, 299, 0, 303, 220, 222, 0,
  0, 316, 303, 202, 0, 214, 310, 299, 0, 208, 0, 209, 206, 221, 0, 0, 206, 233, 216, 214, 0, 0,
  299, 298, 415, 0, 404, 499, 504, 0, 0, 307, 299, 412, 0, 393, 304, 326, 0, 0, 205, 207, 430, 0,
  405, 314, 311, 0, 0, 215, 217, 313, 0, 299, 303, 296, 0, 0, 416, 429, 204, 207, 0, 0, 305, 309,
  207, 0, 224, 300, 305, 0, 0, 219, 204, 423, 0, 460, 315, 311, 0, 199, 213, 0, 0, 305, 298, 211,
  0, 205, 304, 311, 0, 0, 322, 314, 435, 0, 417, 422, 421, 0, 0, 303, 320, 428, 0, 402, 524, 539,
  0, 0, 433, 451, 509, 0, 502, 501, 509, 0, 0, 602, 584, 308, 0, 309, 429, 424, 0, 0, 503, 506,
  403, 0, 442, 417, 417, 0, 0, 326, 304, 210, 0, 242, 307, 310, 0, 0, 494, 487, 407, 0, 418, 441,
  395, 0, 0, 293, 324]

theorem paths_eq : openPaths subDepth (top 169) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 169) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 9 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 10 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 13 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 15 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 17 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 18 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 19 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 22 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 23 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 24 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 26 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 27 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 28 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 31 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 32 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 33 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 35 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 36 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 37 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 40 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 41 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 42 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 44 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 45 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 46 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 49 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 51 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 53 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 54 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 55 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 58 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 59 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 60 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 62 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 63 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 64 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 67 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 68 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 69 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 71 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 72 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 73 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 76 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 77 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 78 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 80 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 82 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 87 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 90 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 94 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 95 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 96 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 98 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 99 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 100 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 103 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 104 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 105 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 107 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 108 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 109 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 112 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 113 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 114 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 116 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 118 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 123 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 126 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 130 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 131 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 132 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 134 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 136 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 140 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 141 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 143 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 144 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 148 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 149 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 152 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 157 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 158 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 159 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 161 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 162 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 166 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 167 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 170 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 172 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 177 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 182 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 185 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 187 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 190 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 191 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 194 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 199 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 201 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 205 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 210 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 215 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 220 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 222 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 224 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 225 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 226 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 229 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 231 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 233 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 235 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 240 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 242 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 244 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 249 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 252 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 256 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 257 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 259 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 263 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 267 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 271 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 273 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 275 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 277 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 283 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 285 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 289 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 293 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 296 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 297 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 298 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 302 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 305 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 306 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 307 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 310 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 311 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 312 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 314 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 315 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 316 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 319 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 320 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 321 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 324 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 325 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 328 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 329 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 330 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 332 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 333 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 334 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 338 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 342 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 346 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 347 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 348 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 350 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 351 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 352 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 356 := forall_lt_chunk a165 (by decide +kernel)
theorem a167 : A 357 := forall_lt_chunk a166 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 169) :=
  covered_of_runs (top_valid 169) paths_eq (by decide) (by decide)
    (fun i hi => a167 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part169
