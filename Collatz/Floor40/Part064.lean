import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 64 of 530 (238 runs). -/

namespace Collatz.Floor40.Part064

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49,
  113, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 19, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 23, 87, 55, 119, 79, 47,
  111, 31]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  297, 0, 329, 240, 209, 0, 0, 414, 403, 314, 0, 297, 303, 314, 0, 0, 403, 418, 525, 0, 534, 421,
  426, 0, 0, 398, 414, 487, 0, 521, 287, 314, 0, 0, 430, 408, 412, 0, 419, 518, 516, 0, 0, 513,
  504, 585, 0, 595, 311, 316, 0, 0, 229, 212, 204, 0, 213, 0, 307, 318, 204, 0, 217, 452, 422, 0,
  0, 321, 305, 507, 0, 504, 411, 418, 0, 0, 425, 424, 310, 0, 296, 200, 207, 0, 0, 294, 310, 337,
  0, 302, 408, 442, 0, 0, 422, 405, 544, 0, 535, 305, 321, 0, 0, 405, 424, 316, 0, 303, 209, 218,
  0, 0, 396, 410, 311, 0, 307, 610, 591, 0, 0, 506, 486, 441, 0, 423, 492, 518, 0, 0, 406, 413,
  502, 0, 504, 321, 302, 0, 0, 427, 406, 445, 0, 413, 291, 306, 0, 0, 429, 418, 515, 0, 524, 614,
  595, 0, 0, 511, 487, 437, 0, 418, 504, 520, 0, 0, 502, 532, 610, 0, 605, 681, 691, 0, 0, 579,
  657, 599, 0, 607, 500, 499, 0, 0, 442, 425, 521, 0, 481, 316, 327, 0, 0, 214, 228, 423, 0, 405,
  316, 317, 0, 0, 301, 300, 446, 0, 410, 506, 506, 0, 0, 431, 419, 0, 302, 306, 217, 0, 217, 320,
  347, 0, 0, 414, 404, 301, 0, 306, 206, 237, 0, 0, 296, 333, 401, 0, 452, 316, 307, 0, 0, 211,
  200, 443, 0, 412, 510, 506, 0, 0, 323, 322, 415, 0, 404, 407, 409, 0, 0, 311, 321, 411, 0, 426,
  512, 497, 0, 0, 582, 593, 510, 0, 517, 454, 404, 0, 0, 516, 517, 306, 0, 298, 205, 210, 0, 0,
  402, 397, 315, 0, 307, 202, 223, 0, 224, 0, 203, 302, 303, 0, 0, 210, 214, 313, 0, 312, 309, 318,
  0, 0, 412, 398, 424, 0, 423, 304, 307, 0, 0, 418, 404, 518, 0, 496, 304, 328, 0, 0, 208, 216,
  225, 0, 229, 0, 310, 301, 203, 0, 216, 408, 397, 0, 0, 301, 305, 216, 209, 0, 0, 324, 307, 201,
  0, 243, 221, 207, 0]

theorem paths_eq : openPaths subDepth (top 64) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 64) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 18 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 20 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 26 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 27 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 29 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 30 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 34 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 35 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 36 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 38 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 39 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 40 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 43 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 44 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 45 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 47 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 48 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 52 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 56 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 59 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 63 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 64 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 68 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 69 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 71 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 72 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 73 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 76 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 77 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 80 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 85 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 87 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 90 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 91 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 94 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 95 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 96 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 98 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 99 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 103 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 104 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 107 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 112 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 113 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 116 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 117 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 118 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 121 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 122 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 123 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 125 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 126 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 127 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 130 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 131 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 132 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 134 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 135 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 139 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 140 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 141 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 143 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 145 := forall_lt_chunk a71 (by decide +kernel)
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
theorem a96 : A 184 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 185 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 186 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 188 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 190 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 195 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 197 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 199 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 203 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 206 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 207 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 208 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 211 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 212 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 215 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 219 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 223 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 224 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 227 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 232 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 234 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 236 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 238 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 243 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 245 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 246 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 247 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 250 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 252 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 254 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 255 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 256 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 260 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 263 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 264 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 265 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 268 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 269 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 270 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 272 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 273 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 274 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 277 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 278 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 279 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 282 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 286 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 288 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 291 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 296 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 298 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 303 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 306 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 310 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 311 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 312 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 314 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 316 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 320 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 321 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 323 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 325 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 330 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 335 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 339 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 340 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 344 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 349 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 351 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 355 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 357 := forall_lt_chunk a165 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 64) :=
  covered_of_runs (top_valid 64) paths_eq (by decide) (by decide)
    (fun i hi => a166 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part064
