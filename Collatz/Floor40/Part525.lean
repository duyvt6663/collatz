import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 525 of 530 (238 runs). -/

namespace Collatz.Floor40.Part525

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 9,
  73, 41, 105, 25, 89, 57, 121, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 61, 3, 67, 35, 99, 19,
  83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  418, 417, 0, 0, 295, 308, 415, 0, 408, 512, 501, 0, 0, 324, 303, 451, 0, 421, 314, 301, 0, 0,
  211, 209, 509, 0, 490, 431, 405, 0, 0, 592, 607, 484, 0, 506, 394, 414, 0, 0, 316, 299, 453, 0,
  407, 527, 526, 0, 0, 530, 505, 410, 0, 425, 401, 391, 0, 0, 301, 299, 516, 0, 523, 414, 398, 0,
  0, 585, 595, 519, 0, 525, 592, 584, 0, 0, 701, 726, 504, 0, 480, 588, 590, 0, 0, 504, 487, 412,
  0, 407, 595, 589, 0, 0, 524, 502, 202, 216, 0, 0, 296, 296, 209, 0, 216, 306, 296, 0, 0, 411,
  419, 309, 0, 311, 221, 209, 0, 0, 309, 322, 425, 0, 409, 488, 509, 0, 0, 405, 406, 406, 0, 399,
  303, 312, 0, 0, 211, 198, 312, 0, 306, 402, 410, 0, 0, 302, 330, 413, 0, 419, 502, 518, 0, 0,
  640, 610, 494, 0, 506, 426, 443, 0, 0, 494, 503, 406, 0, 402, 505, 506, 0, 0, 312, 307, 402, 0,
  404, 303, 312, 0, 0, 210, 210, 416, 0, 417, 298, 316, 0, 0, 295, 310, 417, 0, 411, 327, 309, 0,
  0, 217, 209, 326, 0, 329, 199, 219, 0, 0, 213, 221, 403, 411, 0, 0, 313, 309, 203, 0, 212, 308,
  315, 0, 0, 499, 523, 390, 0, 409, 416, 430, 0, 0, 339, 305, 200, 208, 0, 0, 305, 294, 204, 0,
  196, 301, 296, 0, 0, 405, 418, 294, 0, 301, 200, 208, 0, 0, 227, 210, 323, 0, 331, 0, 221, 206,
  0, 205, 204, 219, 216, 0, 0, 299, 313, 318, 0, 298, 400, 414, 0, 0, 416, 434, 302, 0, 301, 411,
  406, 0, 0, 503, 526, 478, 0, 496, 431, 414, 0, 0, 412, 410, 313, 0, 324, 503, 517, 0, 0, 416,
  430, 584, 0, 618, 512, 485, 0, 0, 229, 205, 306, 0, 317, 208, 0, 199, 306, 316, 0, 0, 308, 305,
  420, 0, 404, 438, 415, 0, 0, 501, 514, 304, 0, 329, 435, 421, 0, 0, 313, 319, 207, 0, 202, 428,
  403, 0, 0, 303, 300]

theorem paths_eq : openPaths subDepth (top 525) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 525) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 9 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 10 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 13 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 15 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 17 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 19 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 27 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 28 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 31 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 32 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 33 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 35 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 36 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 37 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 41 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 44 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 45 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 46 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 49 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 50 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 51 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 53 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 54 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 58 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 60 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 62 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 63 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 64 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 67 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 68 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 69 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 71 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 72 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 73 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 76 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 77 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 78 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 80 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 81 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 82 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 85 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 86 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 87 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 89 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 90 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 91 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 94 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 95 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 97 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 101 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 105 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 109 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 110 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 113 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 118 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 120 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 122 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 123 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 124 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 127 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 128 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 129 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 131 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 133 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 138 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 141 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 142 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 146 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 149 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 150 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 151 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 154 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 155 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 156 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 158 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 159 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 160 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 163 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 164 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 165 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 167 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 168 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 169 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 172 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 174 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 176 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 178 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 183 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 185 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 187 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 191 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 194 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 196 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 201 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 204 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 209 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 211 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 215 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 219 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 223 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 224 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 225 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 228 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 229 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 233 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 238 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 240 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 244 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 248 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 251 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 256 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 260 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 265 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 268 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 272 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 275 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 277 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 280 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 281 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 284 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 286 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 289 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 290 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 291 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 293 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 294 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 295 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 298 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 299 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 302 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 303 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 304 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 307 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 308 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 309 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 311 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 312 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 313 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 317 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 320 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 324 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 328 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 330 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 332 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 333 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 334 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 337 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 338 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 339 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 342 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 343 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 347 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 351 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 352 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 356 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 357 := forall_lt_chunk a160 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 525) :=
  covered_of_runs (top_valid 525) paths_eq (by decide) (by decide)
    (fun i hi => a161 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part525
