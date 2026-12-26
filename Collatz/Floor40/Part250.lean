import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 250 of 530 (238 runs). -/

namespace Collatz.Floor40.Part250

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 42, 106, 26, 90, 58, 122,
  70, 38, 102, 14, 78, 46, 110, 30, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25,
  89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99,
  19, 83, 51, 115, 11, 75, 43, 107, 27, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111,
  31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 208, 218, 318, 0, 314, 212, 194, 0, 0, 316, 297, 430, 0, 407, 306, 290, 0, 0, 212, 205, 318,
  0, 313, 428, 415, 0, 0, 529, 493, 419, 0, 441, 415, 430, 0, 0, 305, 309, 222, 0, 218, 329, 312,
  0, 0, 430, 455, 334, 0, 313, 421, 405, 0, 0, 516, 513, 587, 0, 617, 509, 497, 0, 0, 400, 411,
  512, 0, 507, 417, 438, 0, 0, 509, 511, 317, 0, 297, 394, 423, 0, 0, 296, 339, 199, 0, 197, 415,
  422, 0, 0, 304, 310, 213, 0, 215, 302, 308, 0, 0, 306, 319, 402, 0, 428, 468, 414, 0, 0, 296,
  323, 411, 0, 465, 489, 493, 0, 0, 202, 213, 208, 217, 0, 0, 293, 312, 429, 0, 409, 311, 318, 0,
  0, 206, 206, 298, 0, 327, 0, 207, 229, 330, 0, 303, 196, 216, 0, 321, 0, 317, 205, 199, 0, 0,
  430, 404, 314, 0, 302, 218, 216, 0, 217, 0, 205, 347, 312, 0, 0, 609, 597, 508, 0, 506, 419, 410,
  0, 0, 501, 501, 418, 0, 411, 501, 501, 0, 0, 317, 301, 459, 0, 428, 307, 292, 0, 0, 212, 212,
  407, 0, 414, 298, 315, 0, 0, 310, 294, 417, 0, 407, 501, 498, 0, 0, 424, 426, 503, 0, 496, 615,
  591, 0, 0, 704, 721, 617, 0, 605, 619, 602, 0, 0, 518, 526, 408, 0, 435, 506, 505, 0, 0, 629,
  600, 529, 0, 495, 407, 422, 0, 0, 489, 496, 396, 0, 423, 506, 511, 0, 0, 294, 322, 432, 0, 419,
  502, 505, 0, 0, 405, 416, 452, 0, 411, 331, 308, 0, 0, 236, 211, 294, 0, 302, 303, 334, 0, 0,
  401, 401, 307, 0, 294, 206, 204, 0, 0, 419, 406, 308, 0, 295, 199, 206, 0, 203, 0, 207, 316, 328,
  0, 0, 303, 309, 435, 0, 435, 495, 511, 0, 0, 423, 425, 426, 0, 411, 308, 312, 0, 0, 231, 211,
  302, 0, 324, 414, 427, 0, 0, 488, 496, 517, 0, 512, 607, 597, 0, 0, 313, 304, 422, 0, 413, 514,
  493, 0, 0, 412, 430]

theorem paths_eq : openPaths subDepth (top 250) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 250) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 29 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 30 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 32 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 34 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 42 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 47 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 50 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 52 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 55 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 56 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 57 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 59 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 60 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 61 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 64 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 65 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 66 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 68 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 69 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 70 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 73 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 74 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 75 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 78 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 79 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 83 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 87 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 88 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 96 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 100 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 102 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 104 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 105 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 106 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 110 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 113 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 114 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 115 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 119 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 124 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 126 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 128 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 130 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 135 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 139 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 143 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 147 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 150 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 154 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 155 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 158 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 162 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 170 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 171 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 173 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 174 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 175 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 178 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 179 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 180 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 182 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 183 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 184 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 187 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 189 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 191 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 193 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 198 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 200 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 202 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 206 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 209 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 210 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 211 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 214 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 215 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 216 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 218 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 219 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 220 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 223 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 224 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 225 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 227 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 228 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 229 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 232 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 233 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 234 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 236 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 237 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 238 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 241 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 242 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 243 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 245 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 246 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 247 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 250 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 251 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 252 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 254 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 255 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 256 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 259 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 261 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 263 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 264 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 265 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 268 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 269 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 270 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 272 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 274 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 279 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 282 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 286 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 287 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 290 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 295 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 296 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 299 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 303 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 307 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 311 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 314 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 315 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 316 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 319 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 320 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 321 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 323 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 325 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 330 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 333 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 334 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 337 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 338 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 339 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 341 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 342 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 343 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 346 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 348 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 350 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 351 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 352 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 355 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 356 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 357 := forall_lt_chunk a164 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 250) :=
  covered_of_runs (top_valid 250) paths_eq (by decide) (by decide)
    (fun i hi => a165 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part250
