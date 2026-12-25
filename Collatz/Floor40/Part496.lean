import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 496 of 530 (252 runs). -/

namespace Collatz.Floor40.Part496

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58,
  122, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55,
  119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  495, 0, 511, 408, 415, 0, 0, 605, 594, 528, 0, 508, 398, 404, 0, 0, 312, 299, 425, 0, 414, 523,
  507, 0, 0, 302, 311, 424, 0, 417, 328, 307, 0, 0, 211, 211, 432, 0, 417, 548, 496, 0, 0, 314,
  296, 409, 0, 428, 630, 593, 0, 0, 707, 685, 518, 0, 520, 601, 590, 0, 0, 517, 505, 409, 0, 423,
  600, 627, 0, 0, 497, 518, 530, 0, 516, 409, 428, 0, 0, 608, 583, 508, 0, 500, 423, 407, 0, 0,
  309, 294, 408, 0, 405, 505, 494, 0, 0, 524, 503, 406, 0, 418, 416, 399, 0, 0, 312, 306, 536, 0,
  500, 406, 412, 0, 0, 605, 593, 537, 0, 503, 632, 617, 0, 0, 708, 679, 516, 0, 508, 607, 614, 0,
  0, 513, 500, 398, 0, 409, 599, 604, 0, 0, 503, 509, 535, 0, 506, 603, 610, 0, 0, 701, 701, 612,
  0, 594, 714, 704, 0, 0, 801, 775, 691, 0, 699, 593, 618, 0, 0, 616, 599, 702, 0, 718, 511, 508,
  0, 0, 599, 597, 510, 0, 510, 442, 405, 0, 0, 616, 615, 514, 0, 503, 427, 413, 0, 0, 318, 309,
  222, 0, 213, 309, 300, 0, 0, 220, 203, 305, 0, 297, 333, 0, 307, 439, 420, 0, 0, 316, 337, 213,
  0, 208, 404, 407, 0, 0, 524, 507, 307, 0, 321, 406, 412, 0, 0, 511, 534, 589, 0, 624, 500, 490,
  0, 0, 435, 414, 528, 0, 503, 410, 404, 0, 0, 401, 414, 303, 0, 296, 219, 206, 0, 0, 314, 313,
  309, 0, 314, 400, 416, 0, 0, 408, 424, 304, 0, 344, 398, 430, 0, 0, 489, 506, 405, 0, 417, 501,
  506, 0, 0, 518, 529, 610, 0, 628, 305, 306, 0, 0, 415, 412, 527, 0, 495, 411, 414, 0, 0, 413,
  410, 496, 0, 524, 486, 494, 0, 0, 604, 640, 614, 0, 615, 534, 499, 0, 0, 610, 634, 699, 0, 732,
  309, 306, 0, 0, 437, 429, 504, 0, 494, 409, 409, 0, 0, 505, 502, 609, 0, 599, 515, 506, 0, 0,
  428, 434, 499, 0, 494, 415, 423, 0, 0, 403, 405, 305, 0, 304, 216, 196, 0, 0, 312, 320, 313, 0,
  304, 406, 439, 0]

theorem paths_eq : openPaths subDepth (top 496) = paths := by decide +kernel

theorem paths_len : paths.length = 126 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 496) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 4 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 9 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 11 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 12 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 13 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 17 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 20 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 21 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 22 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 25 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 27 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 29 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 31 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 36 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 38 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 39 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 40 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 43 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 45 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 47 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 48 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 49 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 52 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 53 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 54 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 56 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 57 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 58 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 61 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 62 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 63 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 65 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 66 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 67 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 70 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 71 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 72 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 74 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 75 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 76 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 79 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 80 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 81 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 83 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 84 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 85 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 89 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 92 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 93 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 94 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 97 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 98 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 99 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 101 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 102 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 103 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 107 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 108 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 110 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 111 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 112 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 115 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 116 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 117 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 119 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 120 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 121 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 124 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 125 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 126 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 128 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 129 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 130 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 133 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 134 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 135 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 137 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 138 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 139 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 142 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 143 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 144 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 146 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 147 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 148 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 151 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 152 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 153 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 155 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 156 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 157 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 160 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 161 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 162 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 164 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 165 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 166 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 169 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 170 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 171 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 173 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 174 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 175 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 178 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 179 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 180 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 182 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 183 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 184 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 187 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 188 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 189 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 191 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 192 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 193 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 197 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 201 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 205 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 209 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 212 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 214 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 218 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 222 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 223 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 226 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 227 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 228 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 231 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 232 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 235 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 236 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 237 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 239 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 240 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 241 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 244 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 245 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 246 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 248 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 249 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 250 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 253 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 254 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 257 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 262 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 264 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 267 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 268 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 271 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 272 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 275 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 277 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 280 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 281 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 282 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 284 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 285 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 286 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 289 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 290 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 291 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 293 := forall_lt_chunk a165 (by decide +kernel)
theorem a167 : A 294 := forall_lt_chunk a166 (by decide +kernel)
theorem a168 : A 298 := forall_lt_chunk a167 (by decide +kernel)
theorem a169 : A 299 := forall_lt_chunk a168 (by decide +kernel)
theorem a170 : A 300 := forall_lt_chunk a169 (by decide +kernel)
theorem a171 : A 302 := forall_lt_chunk a170 (by decide +kernel)
theorem a172 : A 303 := forall_lt_chunk a171 (by decide +kernel)
theorem a173 : A 304 := forall_lt_chunk a172 (by decide +kernel)
theorem a174 : A 307 := forall_lt_chunk a173 (by decide +kernel)
theorem a175 : A 308 := forall_lt_chunk a174 (by decide +kernel)
theorem a176 : A 309 := forall_lt_chunk a175 (by decide +kernel)
theorem a177 : A 311 := forall_lt_chunk a176 (by decide +kernel)
theorem a178 : A 312 := forall_lt_chunk a177 (by decide +kernel)
theorem a179 : A 313 := forall_lt_chunk a178 (by decide +kernel)
theorem a180 : A 316 := forall_lt_chunk a179 (by decide +kernel)
theorem a181 : A 317 := forall_lt_chunk a180 (by decide +kernel)
theorem a182 : A 318 := forall_lt_chunk a181 (by decide +kernel)
theorem a183 : A 320 := forall_lt_chunk a182 (by decide +kernel)
theorem a184 : A 321 := forall_lt_chunk a183 (by decide +kernel)
theorem a185 : A 322 := forall_lt_chunk a184 (by decide +kernel)
theorem a186 : A 325 := forall_lt_chunk a185 (by decide +kernel)
theorem a187 : A 326 := forall_lt_chunk a186 (by decide +kernel)
theorem a188 : A 327 := forall_lt_chunk a187 (by decide +kernel)
theorem a189 : A 329 := forall_lt_chunk a188 (by decide +kernel)
theorem a190 : A 330 := forall_lt_chunk a189 (by decide +kernel)
theorem a191 : A 334 := forall_lt_chunk a190 (by decide +kernel)
theorem a192 : A 335 := forall_lt_chunk a191 (by decide +kernel)
theorem a193 : A 336 := forall_lt_chunk a192 (by decide +kernel)
theorem a194 : A 338 := forall_lt_chunk a193 (by decide +kernel)
theorem a195 : A 339 := forall_lt_chunk a194 (by decide +kernel)
theorem a196 : A 340 := forall_lt_chunk a195 (by decide +kernel)
theorem a197 : A 343 := forall_lt_chunk a196 (by decide +kernel)
theorem a198 : A 344 := forall_lt_chunk a197 (by decide +kernel)
theorem a199 : A 345 := forall_lt_chunk a198 (by decide +kernel)
theorem a200 : A 347 := forall_lt_chunk a199 (by decide +kernel)
theorem a201 : A 348 := forall_lt_chunk a200 (by decide +kernel)
theorem a202 : A 349 := forall_lt_chunk a201 (by decide +kernel)
theorem a203 : A 352 := forall_lt_chunk a202 (by decide +kernel)
theorem a204 : A 353 := forall_lt_chunk a203 (by decide +kernel)
theorem a205 : A 354 := forall_lt_chunk a204 (by decide +kernel)
theorem a206 : A 356 := forall_lt_chunk a205 (by decide +kernel)
theorem a207 : A 357 := forall_lt_chunk a206 (by decide +kernel)
theorem a208 : A 358 := forall_lt_chunk a207 (by decide +kernel)
theorem a209 : A 361 := forall_lt_chunk a208 (by decide +kernel)
theorem a210 : A 362 := forall_lt_chunk a209 (by decide +kernel)
theorem a211 : A 365 := forall_lt_chunk a210 (by decide +kernel)
theorem a212 : A 370 := forall_lt_chunk a211 (by decide +kernel)
theorem a213 : A 372 := forall_lt_chunk a212 (by decide +kernel)
theorem a214 : A 375 := forall_lt_chunk a213 (by decide +kernel)
theorem a215 : A 376 := forall_lt_chunk a214 (by decide +kernel)
theorem a216 : A 378 := forall_lt_chunk a215 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 496) :=
  covered_of_runs (top_valid 496) paths_eq (by decide) (by decide)
    (fun i hi => a216 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part496
