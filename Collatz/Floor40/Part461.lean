import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 461 of 530 (238 runs). -/

namespace Collatz.Floor40.Part461

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76,
  44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 26, 90, 58, 122, 6, 70,
  102, 54, 14, 78, 46, 110, 30, 94, 62, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  210, 0, 231, 315, 305, 0, 204, 209, 0, 0, 311, 303, 305, 0, 294, 416, 424, 0, 0, 404, 409, 509,
  0, 499, 313, 313, 0, 0, 420, 431, 324, 0, 307, 217, 215, 0, 0, 422, 418, 312, 0, 348, 504, 514,
  0, 0, 421, 419, 411, 0, 420, 309, 333, 0, 0, 516, 521, 429, 0, 399, 595, 625, 0, 0, 500, 510,
  443, 0, 428, 323, 303, 0, 0, 421, 407, 497, 0, 520, 314, 321, 0, 0, 434, 400, 304, 0, 306, 208,
  210, 0, 0, 429, 414, 308, 0, 327, 198, 210, 0, 0, 309, 310, 533, 0, 495, 410, 464, 0, 0, 418,
  418, 316, 0, 316, 329, 304, 0, 0, 201, 211, 201, 0, 212, 0, 306, 312, 216, 0, 205, 436, 422, 0,
  0, 331, 314, 200, 0, 205, 303, 329, 0, 203, 0, 213, 210, 0, 204, 0, 295, 305, 437, 0, 407, 300,
  300, 0, 0, 210, 209, 303, 0, 317, 210, 202, 0, 0, 203, 214, 515, 515, 0, 0, 407, 425, 587, 0,
  613, 579, 499, 0, 0, 412, 428, 300, 0, 320, 424, 423, 0, 0, 529, 542, 305, 0, 321, 404, 415, 0,
  0, 301, 309, 214, 0, 200, 416, 402, 0, 0, 522, 501, 323, 0, 296, 414, 405, 0, 0, 610, 618, 684,
  0, 697, 510, 501, 0, 0, 612, 625, 514, 0, 506, 406, 433, 0, 0, 595, 609, 510, 0, 503, 487, 501,
  0, 0, 407, 407, 598, 0, 598, 491, 496, 0, 0, 416, 413, 311, 0, 308, 420, 430, 0, 0, 487, 508,
  299, 0, 342, 429, 430, 0, 0, 494, 527, 407, 0, 452, 404, 405, 0, 0, 309, 312, 204, 0, 220, 313,
  319, 0, 0, 320, 327, 415, 0, 433, 316, 319, 0, 0, 232, 208, 308, 0, 303, 214, 202, 0, 0, 215,
  206, 409, 416, 0, 0, 489, 519, 298, 0, 305, 401, 428, 0, 0, 305, 316, 230, 0, 223, 424, 407, 0,
  0, 306, 316, 599, 0, 602, 513, 498, 0, 0, 410, 408, 504, 0, 505, 396, 425, 0, 0, 507, 560, 316,
  0, 306, 417, 415, 0]

theorem paths_eq : openPaths subDepth (top 461) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 461) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 20 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 21 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 23 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 28 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 32 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 37 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 41 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 42 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 43 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 46 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 47 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 48 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 50 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 52 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 55 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 56 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 57 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 59 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 60 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 61 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 64 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 65 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 66 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 68 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 70 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 74 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 75 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 77 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 78 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 82 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 83 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 86 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 91 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 92 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 95 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 100 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 102 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 104 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 105 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 106 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 109 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 110 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 113 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 115 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 120 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 125 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 129 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 130 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 134 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 138 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 141 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 146 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 149 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 152 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 154 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 159 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 162 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 167 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 169 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 172 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 173 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 174 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 176 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 177 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 178 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 181 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 182 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 185 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 187 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 190 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 191 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 192 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 195 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 196 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 200 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 204 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 205 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 208 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 209 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 210 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 213 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 214 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 217 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 218 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 219 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 221 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 222 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 223 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 226 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 227 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 228 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 230 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 231 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 232 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 235 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 236 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 237 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 239 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 240 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 241 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 244 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 245 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 246 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 248 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 249 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 250 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 253 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 254 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 257 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 259 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 262 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 263 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 264 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 267 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 268 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 271 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 272 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 273 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 275 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 276 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 277 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 281 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 285 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 289 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 291 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 293 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 295 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 300 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 303 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 308 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 310 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 313 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 314 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 315 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 318 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 319 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 323 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 327 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 328 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 332 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 333 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 335 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 336 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 337 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 340 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 341 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 342 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 344 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 345 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 346 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 349 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 350 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 351 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 354 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 355 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 357 := forall_lt_chunk a164 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 461) :=
  covered_of_runs (top_valid 461) paths_eq (by decide) (by decide)
    (fun i hi => a165 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part461
