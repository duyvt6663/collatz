import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 253 of 530 (238 runs). -/

namespace Collatz.Floor40.Part253

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49,
  113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 19, 83, 115, 107, 27, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111,
  95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  445, 404, 0, 0, 319, 306, 209, 0, 196, 308, 309, 0, 0, 205, 211, 309, 0, 298, 0, 203, 210, 318,
  0, 310, 412, 414, 0, 0, 301, 311, 201, 0, 204, 412, 401, 0, 0, 519, 500, 327, 0, 311, 425, 407,
  0, 0, 527, 503, 616, 0, 581, 487, 500, 0, 0, 416, 418, 498, 0, 491, 409, 435, 0, 0, 428, 418,
  326, 0, 326, 205, 203, 0, 0, 306, 323, 303, 0, 314, 415, 397, 0, 0, 412, 399, 303, 0, 295, 411,
  419, 0, 0, 504, 510, 410, 0, 419, 559, 501, 0, 0, 492, 483, 612, 0, 587, 332, 310, 0, 0, 421,
  407, 513, 0, 488, 411, 401, 0, 0, 411, 397, 508, 0, 518, 547, 500, 0, 0, 591, 587, 612, 0, 616,
  502, 517, 0, 0, 606, 619, 688, 0, 713, 313, 329, 0, 0, 400, 401, 508, 0, 511, 438, 424, 0, 0,
  569, 511, 611, 0, 602, 520, 531, 0, 0, 399, 398, 532, 0, 487, 407, 405, 0, 0, 415, 441, 299, 0,
  309, 232, 230, 0, 0, 312, 312, 302, 0, 305, 407, 399, 0, 0, 312, 295, 439, 0, 411, 517, 501, 0,
  0, 404, 409, 440, 0, 416, 305, 316, 0, 0, 219, 217, 311, 0, 322, 413, 397, 0, 0, 504, 493, 508,
  0, 514, 611, 583, 0, 0, 314, 308, 428, 0, 413, 504, 511, 0, 0, 407, 405, 322, 0, 317, 196, 211,
  0, 0, 403, 405, 299, 0, 309, 211, 0, 214, 308, 319, 0, 0, 209, 218, 311, 0, 305, 298, 318, 0, 0,
  424, 426, 398, 0, 407, 295, 305, 0, 0, 415, 410, 488, 0, 536, 447, 408, 0, 0, 296, 311, 192, 0,
  199, 298, 307, 0, 0, 222, 207, 318, 0, 317, 0, 221, 200, 211, 0, 195, 210, 204, 0, 203, 0, 208,
  299, 337, 0, 0, 405, 411, 543, 0, 498, 311, 325, 0, 0, 421, 406, 308, 0, 303, 207, 204, 0, 0,
  470, 425, 303, 0, 315, 227, 219, 0, 0, 312, 299, 307, 0, 306, 433, 407, 0, 210, 0, 206, 314, 307,
  0, 0, 201, 231]

theorem paths_eq : openPaths subDepth (top 253) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 253) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 37 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 38 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 47 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 48 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 50 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 51 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 52 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 55 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 56 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 57 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 59 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 60 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 61 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 64 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 65 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 68 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 73 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 75 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 78 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 79 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 82 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 83 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 86 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 88 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 91 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 93 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 95 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 96 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 97 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 100 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 101 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 102 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 104 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 105 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 109 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 110 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 111 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 113 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 114 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 115 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 118 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 119 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 120 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 122 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 123 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 124 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 127 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 128 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 129 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 131 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 132 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 133 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 136 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 137 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 138 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 140 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 141 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 145 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 146 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 147 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 149 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 150 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 151 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 154 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 155 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 156 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 158 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 159 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 160 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 163 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 165 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 167 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 168 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 169 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 172 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 173 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 176 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 181 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 183 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 186 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 187 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 191 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 194 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 195 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 196 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 199 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 200 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 201 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 203 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 205 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 210 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 213 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 214 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 217 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 218 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 219 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 221 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 222 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 223 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 226 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 228 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 230 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 231 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 232 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 235 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 236 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 239 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 244 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 245 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 248 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 252 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 256 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 260 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 262 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 266 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 267 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 269 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 271 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 275 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 276 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 278 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 279 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 280 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 284 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 288 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 292 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 296 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 300 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 304 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 309 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 313 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 314 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 315 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 317 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 318 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 322 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 323 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 326 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 331 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 332 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 335 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 340 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 342 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 345 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 346 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 350 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 352 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 357 := forall_lt_chunk a163 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 253) :=
  covered_of_runs (top_valid 253) paths_eq (by decide) (by decide)
    (fun i hi => a164 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part253
