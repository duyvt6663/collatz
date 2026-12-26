import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 481 of 530 (238 runs). -/

namespace Collatz.Floor40.Part481

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 116, 12, 76, 44, 108, 28,
  92, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22,
  86, 54, 118, 14, 78, 46, 110, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89,
  121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31,
  95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  304, 314, 0, 0, 416, 447, 312, 0, 309, 203, 197, 0, 0, 397, 423, 533, 0, 508, 289, 310, 0, 0,
  405, 411, 208, 0, 195, 314, 299, 0, 213, 0, 207, 208, 200, 0, 0, 302, 315, 311, 0, 334, 407, 414,
  0, 0, 321, 308, 203, 0, 202, 224, 206, 0, 210, 0, 227, 426, 409, 0, 0, 310, 318, 212, 0, 206,
  302, 314, 0, 0, 204, 195, 298, 0, 313, 0, 216, 209, 403, 0, 407, 531, 502, 0, 0, 306, 333, 408,
  0, 424, 406, 417, 0, 0, 491, 508, 501, 0, 532, 594, 597, 0, 0, 295, 306, 419, 0, 401, 514, 518,
  0, 0, 395, 417, 423, 0, 397, 312, 337, 0, 0, 212, 214, 319, 0, 312, 508, 487, 0, 0, 424, 397,
  451, 0, 441, 309, 312, 0, 0, 234, 222, 302, 0, 299, 335, 298, 0, 0, 420, 412, 325, 0, 340, 210,
  210, 0, 0, 405, 438, 321, 0, 305, 207, 0, 202, 291, 340, 0, 0, 435, 439, 297, 0, 303, 392, 416,
  0, 0, 543, 506, 331, 0, 300, 411, 429, 0, 0, 304, 305, 211, 0, 205, 427, 441, 0, 0, 304, 320,
  209, 0, 220, 310, 310, 0, 0, 207, 210, 305, 0, 309, 0, 211, 196, 519, 0, 498, 421, 412, 0, 0,
  404, 424, 321, 0, 346, 202, 199, 0, 0, 297, 312, 316, 0, 325, 396, 425, 0, 0, 515, 497, 620, 0,
  592, 500, 517, 0, 0, 422, 396, 505, 0, 518, 402, 417, 0, 0, 409, 427, 366, 0, 309, 718, 705, 0,
  0, 594, 603, 613, 0, 606, 513, 498, 0, 0, 397, 409, 495, 0, 504, 517, 512, 0, 0, 621, 613, 411,
  0, 423, 511, 509, 0, 0, 515, 504, 591, 0, 598, 320, 317, 0, 0, 440, 420, 520, 0, 492, 427, 423,
  0, 0, 424, 423, 325, 0, 315, 211, 210, 0, 0, 322, 302, 522, 0, 501, 403, 424, 0, 0, 403, 420,
  303, 0, 322, 295, 295, 0, 0, 428, 437, 517, 0, 512, 430, 425, 0, 0, 528, 501, 605, 0, 608, 516,
  502, 0, 0, 409, 396]

theorem paths_eq : openPaths subDepth (top 481) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 481) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 23 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 26 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 28 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 33 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 38 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 47 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 58 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 87 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 89 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 90 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 91 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 94 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 95 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 96 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 98 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 99 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 100 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 103 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 105 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 107 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 108 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 109 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 112 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 113 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 114 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 116 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 118 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 123 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 126 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 127 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 130 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 131 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 132 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 134 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 136 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 141 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 144 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 148 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 149 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 152 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 157 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 158 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 161 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 165 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 170 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 178 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 179 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 180 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 183 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 184 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 188 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 192 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 193 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 197 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 201 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 205 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 209 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 213 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 215 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 216 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 217 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 220 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 221 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 224 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 229 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 231 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 234 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 235 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 238 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 239 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 240 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 242 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 243 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 244 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 247 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 248 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 249 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 251 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 252 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 253 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 256 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 257 := forall_lt_chunk a105 (by decide +kernel)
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
theorem a125 : A 287 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 288 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 289 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 292 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 293 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 294 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 296 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 297 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 301 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 302 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 303 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 305 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 306 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 307 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 310 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 311 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 314 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 319 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 321 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 323 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 324 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 325 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 328 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 329 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 332 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 334 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 338 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 339 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 341 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 342 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 343 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 346 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 347 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 348 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 350 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 351 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 352 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 355 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 356 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 357 := forall_lt_chunk a163 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 481) :=
  covered_of_runs (top_valid 481) paths_eq (by decide) (by decide)
    (fun i hi => a164 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part481
