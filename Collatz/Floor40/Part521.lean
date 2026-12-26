import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 521 of 530 (238 runs). -/

namespace Collatz.Floor40.Part521

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6,
  70, 38, 102, 22, 54, 118, 30, 94, 62, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 51,
  115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 315, 320, 412, 0, 418, 502, 513, 0, 0, 413, 443, 442, 0, 417, 315, 303, 0, 0, 216, 212, 311,
  0, 287, 316, 313, 0, 0, 417, 429, 301, 0, 288, 217, 207, 0, 0, 301, 317, 219, 0, 202, 208, 213,
  0, 407, 0, 413, 521, 533, 0, 0, 302, 316, 407, 0, 395, 333, 315, 0, 0, 203, 216, 396, 0, 441,
  314, 318, 0, 0, 605, 593, 517, 0, 492, 416, 402, 0, 0, 499, 535, 417, 0, 419, 540, 517, 0, 0,
  301, 307, 416, 0, 422, 194, 200, 0, 205, 0, 207, 318, 304, 0, 0, 404, 417, 307, 0, 293, 204, 209,
  0, 0, 315, 303, 421, 0, 426, 302, 318, 0, 0, 403, 443, 498, 0, 542, 294, 320, 0, 0, 398, 431,
  301, 0, 321, 209, 204, 0, 0, 305, 331, 201, 0, 197, 409, 406, 0, 0, 322, 307, 199, 0, 203, 0,
  209, 219, 298, 0, 315, 0, 318, 302, 221, 0, 199, 209, 204, 0, 309, 0, 316, 200, 220, 0, 0, 410,
  405, 305, 0, 312, 310, 317, 0, 0, 408, 409, 507, 0, 511, 422, 418, 0, 0, 426, 416, 486, 0, 497,
  299, 302, 0, 0, 407, 410, 405, 0, 454, 503, 502, 0, 0, 519, 501, 622, 0, 622, 641, 588, 0, 0,
  511, 507, 422, 0, 425, 491, 496, 0, 0, 409, 410, 506, 0, 501, 321, 319, 0, 0, 407, 419, 617, 0,
  576, 510, 513, 0, 0, 427, 438, 528, 0, 505, 693, 686, 0, 0, 582, 594, 605, 0, 603, 522, 510, 0,
  0, 310, 300, 213, 0, 204, 412, 416, 0, 0, 318, 314, 206, 0, 213, 0, 216, 204, 321, 0, 308, 207,
  215, 0, 0, 306, 316, 303, 0, 318, 415, 408, 0, 0, 416, 420, 296, 0, 326, 400, 415, 0, 0, 527,
  497, 428, 0, 424, 520, 507, 0, 0, 513, 517, 627, 0, 584, 315, 313, 0, 0, 415, 413, 512, 0, 520,
  411, 450, 0, 0, 427, 412, 317, 0, 335, 212, 216, 0, 0, 324, 304, 486, 0, 511, 422, 424, 0, 0,
  396, 428, 335, 0, 316]

theorem paths_eq : openPaths subDepth (top 521) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 521) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 6 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 10 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 12 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 14 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 16 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 21 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 24 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 32 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 37 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 39 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 43 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 47 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 48 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 49 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 52 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 54 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 56 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 58 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 63 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 65 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 67 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 70 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 71 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 72 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 74 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 75 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 76 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 79 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 80 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 81 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 83 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 84 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 85 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 88 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 90 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 92 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 94 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 99 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 103 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 104 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 107 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 112 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 114 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 116 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 118 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 122 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 123 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 125 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 126 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 130 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 131 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 134 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 139 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 141 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 144 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 145 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 149 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 154 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 158 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 161 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 165 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 170 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 176 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 179 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 181 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 185 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 186 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 188 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 189 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 190 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 193 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 194 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 195 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 197 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 199 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 203 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 204 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 206 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 207 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 208 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 211 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 212 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 213 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 215 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 216 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 217 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 220 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 221 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 222 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 224 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 225 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 226 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 229 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 230 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 231 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 233 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 234 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 238 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 239 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 240 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 242 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 243 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 244 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 247 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 248 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 249 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 251 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 252 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 253 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 256 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 257 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 258 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 260 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 261 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 262 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 265 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 267 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 270 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 271 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 275 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 280 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 284 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 289 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 291 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 294 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 295 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 298 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 299 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 302 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 304 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 307 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 308 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 309 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 311 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 312 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 313 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 316 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 317 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 318 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 320 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 321 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 325 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 326 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 327 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 329 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 330 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 331 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 334 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 335 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 338 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 343 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 345 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 347 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 348 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 349 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 352 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 353 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 356 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 357 := forall_lt_chunk a165 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 521) :=
  covered_of_runs (top_valid 521) paths_eq (by decide) (by decide)
    (fun i hi => a166 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part521
