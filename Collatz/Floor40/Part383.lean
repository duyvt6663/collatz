import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 383 of 530 (238 runs). -/

namespace Collatz.Floor40.Part383

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 19, 83, 51, 115, 11, 43, 107, 27, 91, 59, 123, 71, 39, 103, 23, 15, 79, 47, 111,
  31, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  405, 408, 0, 0, 497, 520, 292, 0, 318, 443, 405, 0, 0, 428, 448, 498, 0, 504, 525, 503, 0, 0,
  604, 616, 306, 0, 321, 404, 402, 0, 0, 500, 524, 391, 0, 418, 406, 407, 0, 0, 314, 300, 214, 0,
  212, 313, 328, 0, 0, 520, 508, 427, 0, 434, 436, 417, 0, 0, 296, 299, 208, 0, 210, 303, 299, 0,
  0, 294, 300, 396, 0, 433, 322, 302, 0, 0, 222, 218, 415, 0, 402, 292, 309, 0, 0, 203, 216, 239,
  208, 0, 0, 303, 296, 623, 0, 612, 484, 503, 0, 0, 406, 419, 499, 0, 494, 390, 438, 0, 0, 498,
  521, 301, 0, 292, 426, 413, 0, 0, 327, 314, 212, 0, 205, 414, 419, 0, 0, 318, 311, 318, 0, 306,
  407, 448, 0, 0, 531, 492, 407, 0, 401, 506, 524, 0, 0, 622, 576, 698, 0, 681, 627, 576, 0, 0,
  589, 620, 490, 0, 510, 401, 425, 0, 0, 491, 510, 611, 0, 604, 525, 496, 0, 0, 422, 407, 501, 0,
  532, 431, 407, 0, 0, 519, 500, 302, 0, 313, 404, 414, 0, 307, 301, 0, 0, 207, 202, 312, 0, 307,
  400, 433, 0, 0, 314, 315, 196, 0, 199, 314, 324, 0, 0, 400, 405, 503, 0, 537, 419, 402, 0, 0,
  417, 416, 319, 0, 314, 199, 202, 0, 0, 299, 308, 407, 0, 427, 324, 305, 0, 0, 414, 416, 523, 0,
  511, 606, 585, 0, 0, 508, 522, 420, 0, 395, 508, 516, 0, 0, 412, 410, 510, 0, 530, 305, 316, 0,
  0, 391, 399, 313, 0, 321, 210, 243, 0, 0, 423, 415, 311, 0, 312, 205, 216, 0, 0, 303, 313, 303,
  0, 304, 414, 403, 0, 0, 411, 441, 305, 0, 298, 404, 409, 0, 0, 509, 496, 217, 0, 240, 0, 239,
  203, 298, 0, 315, 419, 428, 0, 0, 313, 309, 203, 0, 203, 305, 300, 0, 217, 0, 207, 310, 307, 0,
  0, 227, 200, 206, 0, 202, 329, 313, 0, 0, 202, 205, 412, 0, 430, 332, 313, 0, 0, 246, 211, 205,
  217, 0, 0, 302, 302]

theorem paths_eq : openPaths subDepth (top 383) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 383) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 9 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 10 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 13 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 14 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 15 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 17 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 18 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 19 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 22 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 23 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 24 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 27 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 28 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 31 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 32 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 33 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 35 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 36 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 37 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 41 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 45 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 49 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 50 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 51 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 53 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 54 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 55 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 59 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 63 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 67 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 69 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 71 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 73 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 78 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 80 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 82 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 87 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 92 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 93 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 95 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 96 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 97 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 100 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 101 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 102 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 104 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 105 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 106 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 109 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 110 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 111 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 114 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 115 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 119 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 123 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 124 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 128 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 131 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 133 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 136 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 137 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 138 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 140 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 141 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 142 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 145 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 146 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 147 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 149 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 150 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 151 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 154 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 155 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 156 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 158 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 159 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 160 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 163 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 164 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 165 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 167 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 168 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 169 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 172 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 173 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 174 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 176 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 177 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 178 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 181 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 182 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 183 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 186 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 187 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 190 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 195 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 198 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 199 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 203 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 207 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 211 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 212 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 213 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 215 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 216 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 217 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 220 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 221 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 224 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 229 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 231 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 233 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 235 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 239 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 240 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 242 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 243 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 244 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 247 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 248 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 249 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 251 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 252 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 253 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 256 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 257 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 258 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 260 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 261 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 265 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 267 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 270 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 274 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 275 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 278 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 283 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 285 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 288 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 289 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 292 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 293 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 296 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 298 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 301 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 302 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 305 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 309 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 312 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 313 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 317 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 321 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 324 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 328 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 333 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 337 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 342 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 344 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 346 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 351 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 356 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 357 := forall_lt_chunk a164 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 383) :=
  covered_of_runs (top_valid 383) paths_eq (by decide) (by decide)
    (fun i hi => a165 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part383
