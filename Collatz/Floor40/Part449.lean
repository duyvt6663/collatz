import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 449 of 530 (252 runs). -/

namespace Collatz.Floor40.Part449

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6,
  70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113,
  9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61,
  125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87,
  55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 488, 507, 421, 0, 416, 413, 403, 0, 0, 315, 293, 517, 0, 506, 421, 436, 0, 0, 584, 622, 514,
  0, 516, 415, 408, 0, 0, 314, 308, 433, 0, 418, 501, 525, 0, 0, 329, 299, 404, 0, 416, 309, 318,
  0, 0, 202, 214, 421, 0, 407, 522, 487, 0, 0, 318, 310, 431, 0, 402, 298, 308, 0, 0, 208, 212,
  411, 0, 462, 306, 310, 0, 0, 212, 213, 304, 0, 352, 304, 298, 0, 0, 431, 410, 0, 307, 325, 202,
  0, 220, 505, 515, 0, 0, 633, 618, 529, 0, 526, 444, 409, 0, 0, 533, 507, 408, 0, 403, 426, 425,
  0, 0, 311, 298, 218, 0, 201, 303, 292, 0, 0, 311, 295, 407, 0, 413, 434, 406, 0, 0, 318, 322,
  416, 0, 400, 504, 508, 0, 0, 605, 601, 502, 0, 494, 606, 625, 0, 0, 703, 686, 503, 0, 484, 601,
  582, 0, 0, 489, 526, 426, 0, 426, 510, 524, 0, 0, 604, 593, 509, 0, 506, 428, 428, 0, 0, 499,
  526, 402, 0, 419, 437, 403, 0, 0, 310, 326, 730, 0, 681, 811, 777, 0, 0, 695, 702, 596, 0, 598,
  697, 714, 0, 0, 611, 589, 596, 0, 614, 505, 489, 0, 0, 499, 504, 410, 0, 414, 602, 610, 0, 0,
  496, 509, 521, 0, 535, 608, 611, 0, 0, 678, 688, 616, 0, 617, 516, 510, 0, 0, 405, 410, 590, 0,
  597, 522, 505, 0, 0, 509, 513, 603, 0, 631, 677, 710, 0, 0, 593, 575, 408, 0, 424, 293, 291, 0,
  0, 408, 424, 488, 0, 546, 600, 580, 0, 0, 489, 508, 407, 0, 407, 494, 507, 0, 0, 421, 429, 505,
  0, 507, 317, 294, 0, 0, 399, 434, 308, 0, 336, 203, 196, 0, 0, 418, 419, 316, 0, 303, 586, 589,
  0, 0, 502, 494, 416, 0, 434, 510, 503, 0, 0, 414, 412, 500, 0, 509, 340, 325, 0, 0, 404, 419,
  401, 0, 398, 310, 317, 0, 0, 412, 404, 573, 0, 522, 647, 620, 0, 0, 495, 504, 432, 0, 431, 513,
  500, 0, 0, 510, 528, 588, 0, 623, 695, 706, 0, 0, 586, 588, 637, 0, 602, 498, 489, 0, 0, 445,
  423, 511, 0, 505]

theorem paths_eq : openPaths subDepth (top 449) = paths := by decide +kernel

theorem paths_len : paths.length = 126 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 449) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 7 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 12 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 14 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 15 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 16 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 19 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 20 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 21 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 23 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 24 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 25 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 29 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 32 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 33 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 34 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 37 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 39 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 41 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 43 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 48 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 50 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 51 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 52 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 55 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 57 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 59 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 61 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 66 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 68 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 70 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 75 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 78 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 82 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 83 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 86 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 90 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 91 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 94 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 95 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 96 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 98 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 99 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 100 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 103 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 104 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 105 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 107 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 108 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 109 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 113 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 117 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 121 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 123 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 125 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 126 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 127 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 131 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 134 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 135 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 136 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 139 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 140 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 141 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 143 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 144 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 145 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 148 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 149 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 150 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 152 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 153 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 154 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 157 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 158 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 159 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 161 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 162 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 163 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 166 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 167 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 168 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 170 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 171 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 172 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 175 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 176 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 177 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 179 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 180 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 181 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 185 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 186 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 188 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 189 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 190 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 193 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 194 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 195 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 197 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 198 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 199 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 202 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 203 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 204 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 206 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 207 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 208 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 211 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 212 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 213 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 215 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 216 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 217 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 220 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 221 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 222 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 224 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 225 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 226 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 229 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 230 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 231 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 233 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 234 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 235 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 238 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 239 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 240 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 242 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 243 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 244 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 247 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 248 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 249 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 251 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 252 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 253 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 256 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 257 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 258 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 260 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 262 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 266 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 267 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 269 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 270 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 271 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 274 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 275 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 276 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 278 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 279 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 280 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 283 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 284 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 285 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 287 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 288 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 292 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 293 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 296 := forall_lt_chunk a165 (by decide +kernel)
theorem a167 : A 301 := forall_lt_chunk a166 (by decide +kernel)
theorem a168 : A 302 := forall_lt_chunk a167 (by decide +kernel)
theorem a169 : A 305 := forall_lt_chunk a168 (by decide +kernel)
theorem a170 : A 306 := forall_lt_chunk a169 (by decide +kernel)
theorem a171 : A 307 := forall_lt_chunk a170 (by decide +kernel)
theorem a172 : A 310 := forall_lt_chunk a171 (by decide +kernel)
theorem a173 : A 311 := forall_lt_chunk a172 (by decide +kernel)
theorem a174 : A 312 := forall_lt_chunk a173 (by decide +kernel)
theorem a175 : A 314 := forall_lt_chunk a174 (by decide +kernel)
theorem a176 : A 315 := forall_lt_chunk a175 (by decide +kernel)
theorem a177 : A 316 := forall_lt_chunk a176 (by decide +kernel)
theorem a178 : A 319 := forall_lt_chunk a177 (by decide +kernel)
theorem a179 : A 320 := forall_lt_chunk a178 (by decide +kernel)
theorem a180 : A 321 := forall_lt_chunk a179 (by decide +kernel)
theorem a181 : A 323 := forall_lt_chunk a180 (by decide +kernel)
theorem a182 : A 324 := forall_lt_chunk a181 (by decide +kernel)
theorem a183 : A 328 := forall_lt_chunk a182 (by decide +kernel)
theorem a184 : A 329 := forall_lt_chunk a183 (by decide +kernel)
theorem a185 : A 330 := forall_lt_chunk a184 (by decide +kernel)
theorem a186 : A 333 := forall_lt_chunk a185 (by decide +kernel)
theorem a187 : A 337 := forall_lt_chunk a186 (by decide +kernel)
theorem a188 : A 338 := forall_lt_chunk a187 (by decide +kernel)
theorem a189 : A 339 := forall_lt_chunk a188 (by decide +kernel)
theorem a190 : A 341 := forall_lt_chunk a189 (by decide +kernel)
theorem a191 : A 342 := forall_lt_chunk a190 (by decide +kernel)
theorem a192 : A 343 := forall_lt_chunk a191 (by decide +kernel)
theorem a193 : A 346 := forall_lt_chunk a192 (by decide +kernel)
theorem a194 : A 347 := forall_lt_chunk a193 (by decide +kernel)
theorem a195 : A 348 := forall_lt_chunk a194 (by decide +kernel)
theorem a196 : A 350 := forall_lt_chunk a195 (by decide +kernel)
theorem a197 : A 351 := forall_lt_chunk a196 (by decide +kernel)
theorem a198 : A 352 := forall_lt_chunk a197 (by decide +kernel)
theorem a199 : A 355 := forall_lt_chunk a198 (by decide +kernel)
theorem a200 : A 356 := forall_lt_chunk a199 (by decide +kernel)
theorem a201 : A 357 := forall_lt_chunk a200 (by decide +kernel)
theorem a202 : A 359 := forall_lt_chunk a201 (by decide +kernel)
theorem a203 : A 360 := forall_lt_chunk a202 (by decide +kernel)
theorem a204 : A 361 := forall_lt_chunk a203 (by decide +kernel)
theorem a205 : A 364 := forall_lt_chunk a204 (by decide +kernel)
theorem a206 : A 365 := forall_lt_chunk a205 (by decide +kernel)
theorem a207 : A 366 := forall_lt_chunk a206 (by decide +kernel)
theorem a208 : A 368 := forall_lt_chunk a207 (by decide +kernel)
theorem a209 : A 369 := forall_lt_chunk a208 (by decide +kernel)
theorem a210 : A 370 := forall_lt_chunk a209 (by decide +kernel)
theorem a211 : A 373 := forall_lt_chunk a210 (by decide +kernel)
theorem a212 : A 374 := forall_lt_chunk a211 (by decide +kernel)
theorem a213 : A 375 := forall_lt_chunk a212 (by decide +kernel)
theorem a214 : A 377 := forall_lt_chunk a213 (by decide +kernel)
theorem a215 : A 378 := forall_lt_chunk a214 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 449) :=
  covered_of_runs (top_valid 449) paths_eq (by decide) (by decide)
    (fun i hi => a215 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part449
