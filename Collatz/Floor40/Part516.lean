import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 516 of 530 (238 runs). -/

namespace Collatz.Floor40.Part516

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 88, 56, 120, 100, 20, 52, 116, 12, 76, 108, 28,
  92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102,
  22, 86, 54, 118, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 105, 25, 89,
  57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19,
  83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111,
  31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  403, 410, 0, 0, 533, 525, 317, 0, 311, 421, 416, 0, 0, 300, 302, 202, 0, 239, 408, 423, 0, 0,
  305, 313, 223, 0, 234, 306, 308, 0, 0, 302, 294, 421, 0, 418, 0, 223, 210, 326, 0, 313, 219, 228,
  0, 0, 230, 229, 218, 0, 216, 0, 215, 202, 298, 0, 309, 220, 210, 0, 0, 318, 311, 205, 194, 0, 0,
  226, 228, 321, 0, 311, 307, 324, 0, 0, 405, 420, 408, 0, 423, 500, 524, 0, 0, 506, 511, 613, 0,
  593, 295, 314, 0, 0, 407, 420, 525, 0, 521, 403, 434, 0, 0, 403, 404, 322, 0, 321, 202, 225, 0,
  0, 294, 294, 516, 0, 497, 409, 412, 0, 0, 400, 425, 321, 0, 296, 199, 209, 0, 0, 307, 315, 314,
  0, 320, 416, 420, 0, 0, 417, 408, 294, 0, 316, 408, 427, 0, 0, 510, 508, 0, 225, 210, 300, 0,
  295, 458, 413, 0, 0, 310, 307, 209, 0, 206, 290, 341, 0, 0, 295, 299, 445, 0, 414, 344, 300, 0,
  0, 208, 197, 416, 0, 457, 519, 492, 0, 0, 322, 295, 411, 0, 415, 211, 208, 0, 0, 304, 323, 204,
  210, 0, 0, 201, 204, 298, 0, 322, 314, 301, 0, 0, 411, 408, 222, 0, 206, 293, 310, 0, 0, 324,
  315, 424, 0, 432, 413, 407, 0, 0, 318, 311, 399, 0, 446, 517, 500, 0, 0, 512, 508, 429, 0, 398,
  402, 426, 0, 0, 304, 305, 535, 0, 505, 412, 423, 0, 0, 591, 608, 496, 0, 498, 402, 400, 0, 0,
  510, 512, 492, 0, 520, 614, 597, 0, 0, 579, 604, 492, 0, 534, 604, 593, 0, 0, 685, 718, 314, 0,
  295, 404, 404, 0, 0, 519, 537, 422, 0, 418, 523, 491, 0, 0, 587, 621, 514, 0, 504, 425, 428, 0,
  0, 511, 530, 428, 0, 388, 422, 410, 0, 0, 309, 325, 201, 0, 216, 320, 301, 0, 0, 315, 315, 432,
  0, 429, 502, 512, 0, 0, 625, 575, 498, 0, 496, 430, 412, 0, 0, 520, 513, 410, 0, 447, 422, 433,
  0, 0, 303, 296]

theorem paths_eq : openPaths subDepth (top 516) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 516) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 9 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 10 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 14 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 19 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 27 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 31 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 35 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 41 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 81 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 82 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 85 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 86 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 87 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 89 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 90 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 94 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 95 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 96 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 98 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 99 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 100 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 103 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 104 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 107 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 112 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 114 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 116 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 117 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 118 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 121 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 122 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 125 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 130 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 132 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 135 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 136 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 139 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 140 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 143 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 145 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 149 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 152 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 155 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 157 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 161 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 165 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 171 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 173 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 175 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 180 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 182 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 183 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 184 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 187 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 189 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 191 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 193 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 197 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 202 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 206 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 208 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 212 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 215 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 217 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 221 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 224 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 225 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 226 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 230 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 233 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 234 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 235 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 238 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 239 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 240 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 242 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 244 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 248 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 249 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 251 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 252 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 253 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 256 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 257 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 258 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 260 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 261 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 262 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 265 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 266 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 267 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 269 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 270 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 271 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 274 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 275 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 276 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 278 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 279 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 280 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 283 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 284 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 285 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 288 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 289 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 292 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 293 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 294 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 296 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 297 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 298 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 301 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 302 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 303 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 305 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 306 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 307 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 310 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 311 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 312 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 314 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 315 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 316 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 320 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 324 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 328 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 330 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 332 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 333 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 334 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 337 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 338 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 339 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 341 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 342 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 343 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 346 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 347 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 348 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 350 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 351 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 352 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 356 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 357 := forall_lt_chunk a164 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 516) :=
  covered_of_runs (top_valid 516) paths_eq (by decide) (by decide)
    (fun i hi => a165 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part516
