import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 51 of 52 (246 runs). -/

namespace Collatz.Floor36.Part051

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 44, 108,
  28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38,
  102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73,
  41, 105, 25, 89, 57, 121, 5, 69, 37, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15,
  79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  162, 0, 156, 250, 292, 0, 0, 358, 372, 244, 0, 240, 358, 344, 0, 0, 462, 478, 375, 0, 354, 247,
  262, 0, 0, 354, 395, 273, 0, 250, 263, 238, 0, 0, 155, 176, 254, 0, 247, 371, 354, 0, 0, 240,
  289, 456, 0, 453, 347, 366, 0, 0, 355, 368, 476, 0, 498, 572, 579, 0, 0, 472, 441, 263, 0, 253,
  0, 253, 250, 341, 0, 353, 463, 457, 0, 0, 358, 353, 241, 0, 246, 348, 379, 0, 0, 474, 447, 344,
  0, 349, 251, 237, 0, 0, 364, 352, 259, 0, 259, 371, 351, 0, 0, 159, 148, 253, 0, 273, 481, 465,
  0, 0, 377, 375, 246, 0, 263, 365, 347, 0, 0, 572, 551, 481, 0, 458, 468, 458, 0, 0, 349, 358,
  443, 0, 455, 564, 574, 0, 0, 560, 547, 649, 0, 675, 347, 364, 0, 0, 528, 451, 625, 0, 593, 453,
  455, 0, 0, 357, 352, 455, 0, 489, 354, 360, 0, 0, 244, 240, 471, 0, 467, 540, 552, 0, 0, 361,
  352, 467, 0, 453, 471, 439, 0, 0, 343, 350, 253, 0, 261, 351, 362, 0, 0, 571, 547, 462, 0, 467,
  502, 493, 0, 0, 352, 378, 467, 0, 450, 347, 358, 0, 0, 442, 481, 577, 0, 551, 661, 650, 0, 0,
  555, 574, 473, 0, 481, 579, 551, 0, 0, 389, 364, 266, 0, 253, 273, 264, 0, 351, 0, 346, 266, 240,
  0, 0, 473, 474, 373, 0, 360, 489, 458, 0, 0, 557, 549, 360, 0, 384, 457, 467, 0, 0, 359, 381,
  246, 0, 260, 460, 457, 0, 0, 362, 367, 348, 0, 377, 265, 250, 0, 0, 464, 451, 380, 0, 344, 341,
  367, 0, 0, 454, 452, 579, 0, 537, 466, 482, 0, 0, 560, 540, 461, 0, 473, 464, 440, 0, 0, 374,
  363, 580, 0, 553, 463, 457, 0, 0, 671, 720, 569, 0, 581, 560, 565, 0, 0, 500, 459, 666, 0, 657,
  548, 572, 0, 0, 443, 447, 379, 0, 351, 455, 459, 0, 0, 581, 571, 460, 0, 467, 569, 547, 0, 0,
  553, 558, 655, 0, 652, 684, 688, 0, 0, 578, 547, 692, 0, 643, 750, 740, 0]

theorem paths_eq : openPaths subDepth (top 51) = paths := by decide +kernel

theorem paths_len : paths.length = 123 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 51) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 18 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 21 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 25 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 27 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 31 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 36 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 43 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 45 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 47 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 49 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 53 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 57 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 58 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 61 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 62 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 65 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 69 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 72 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 73 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 76 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 78 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 81 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 85 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 86 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 89 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 91 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 95 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 98 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 100 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 105 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 108 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 109 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 112 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 114 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 117 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 121 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 122 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 123 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 125 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 126 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 127 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 130 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 132 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 134 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 135 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 136 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 139 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 140 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 141 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 143 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 144 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 148 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 149 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 150 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 152 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 153 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 154 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 157 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 159 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 161 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 162 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 166 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 168 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 170 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 171 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 172 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 175 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 177 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 179 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 180 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 181 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 185 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 188 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 190 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 193 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 194 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 195 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 197 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 198 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 199 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 202 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 204 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 206 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 208 := forall_lt_chunk a92 (by decide +kernel)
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
theorem a106 : A 231 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 235 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 239 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 241 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 245 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 246 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 249 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 250 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 253 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 254 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 255 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 258 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 259 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 262 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 264 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 267 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 268 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 271 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 273 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 276 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 280 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 281 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 282 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 285 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 289 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 290 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 291 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 293 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 294 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 295 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 298 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 299 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 300 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 302 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 303 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 304 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 307 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 309 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 311 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 312 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 313 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 316 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 317 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 318 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 320 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 321 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 322 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 325 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 326 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 327 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 329 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 330 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 331 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 334 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 335 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 336 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 339 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 340 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 343 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 344 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 345 := forall_lt_chunk a165 (by decide +kernel)
theorem a167 : A 347 := forall_lt_chunk a166 (by decide +kernel)
theorem a168 : A 348 := forall_lt_chunk a167 (by decide +kernel)
theorem a169 : A 349 := forall_lt_chunk a168 (by decide +kernel)
theorem a170 : A 352 := forall_lt_chunk a169 (by decide +kernel)
theorem a171 : A 353 := forall_lt_chunk a170 (by decide +kernel)
theorem a172 : A 354 := forall_lt_chunk a171 (by decide +kernel)
theorem a173 : A 356 := forall_lt_chunk a172 (by decide +kernel)
theorem a174 : A 357 := forall_lt_chunk a173 (by decide +kernel)
theorem a175 : A 358 := forall_lt_chunk a174 (by decide +kernel)
theorem a176 : A 361 := forall_lt_chunk a175 (by decide +kernel)
theorem a177 : A 362 := forall_lt_chunk a176 (by decide +kernel)
theorem a178 : A 363 := forall_lt_chunk a177 (by decide +kernel)
theorem a179 : A 365 := forall_lt_chunk a178 (by decide +kernel)
theorem a180 : A 366 := forall_lt_chunk a179 (by decide +kernel)
theorem a181 : A 367 := forall_lt_chunk a180 (by decide +kernel)
theorem a182 : A 369 := forall_lt_chunk a181 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 51) :=
  covered_of_runs (top_valid 51) paths_eq (by decide) (by decide)
    (fun i hi => a182 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part051
