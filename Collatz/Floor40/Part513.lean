import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 513 of 530 (238 runs). -/

namespace Collatz.Floor40.Part513

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 21, 85, 53, 117, 77, 45, 109, 29, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  458, 418, 0, 0, 506, 510, 310, 0, 314, 408, 441, 0, 0, 321, 322, 204, 0, 217, 402, 421, 0, 0,
  309, 316, 604, 0, 614, 496, 487, 0, 0, 405, 421, 519, 0, 514, 427, 418, 0, 0, 488, 510, 304, 0,
  311, 428, 427, 0, 0, 427, 418, 300, 0, 333, 421, 428, 0, 0, 537, 490, 602, 0, 592, 499, 513, 0,
  0, 426, 429, 487, 0, 513, 520, 504, 0, 0, 602, 611, 690, 0, 683, 592, 589, 0, 0, 583, 643, 513,
  0, 508, 418, 414, 0, 0, 494, 534, 314, 0, 326, 207, 200, 0, 0, 207, 211, 326, 315, 0, 0, 201,
  218, 451, 0, 431, 300, 308, 0, 0, 531, 513, 404, 0, 426, 401, 410, 0, 0, 321, 334, 207, 0, 201,
  313, 308, 0, 0, 322, 316, 422, 0, 400, 407, 426, 0, 0, 494, 503, 310, 0, 292, 403, 416, 0, 0,
  404, 397, 517, 0, 515, 490, 483, 0, 0, 615, 606, 314, 0, 325, 418, 419, 0, 0, 510, 507, 438, 0,
  417, 410, 401, 0, 0, 328, 320, 204, 0, 211, 312, 323, 0, 0, 320, 331, 215, 0, 202, 446, 423, 0,
  0, 314, 327, 206, 0, 200, 0, 213, 201, 317, 0, 302, 199, 199, 0, 0, 300, 326, 297, 0, 311, 429,
  415, 0, 0, 428, 411, 292, 0, 321, 430, 428, 0, 0, 501, 496, 305, 0, 332, 210, 214, 0, 0, 209,
  212, 299, 311, 0, 0, 211, 207, 423, 0, 418, 315, 326, 0, 223, 0, 202, 296, 303, 0, 0, 198, 205,
  216, 0, 233, 299, 317, 0, 0, 446, 408, 319, 0, 301, 223, 224, 0, 0, 455, 396, 492, 0, 512, 320,
  297, 0, 0, 421, 420, 404, 0, 414, 316, 302, 0, 0, 405, 412, 535, 0, 483, 591, 609, 0, 0, 517,
  534, 403, 0, 415, 503, 487, 0, 301, 320, 0, 0, 218, 230, 297, 0, 305, 416, 416, 0, 0, 289, 333,
  200, 0, 200, 310, 299, 0, 0, 402, 426, 506, 0, 495, 407, 415, 0, 0, 398, 405, 314, 0, 328, 208,
  201, 0, 0, 308, 321]

theorem paths_eq : openPaths subDepth (top 513) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 513) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 9 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 10 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 14 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 19 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 24 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 26 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 27 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 28 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 31 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 32 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 33 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 35 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 36 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 37 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 40 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 41 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 42 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 45 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 46 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 49 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 50 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 53 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 55 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 58 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 59 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 60 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 62 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 63 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 64 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 67 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 68 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 69 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 71 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 72 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 73 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 76 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 77 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 78 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 80 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 81 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 82 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 85 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 86 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 87 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 89 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 90 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 91 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 94 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 95 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 96 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 99 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 104 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 106 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 111 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 113 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 115 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 118 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 119 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 120 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 122 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 123 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 124 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 128 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 132 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 136 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 138 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 140 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 141 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 142 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 145 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 146 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 147 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 150 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 151 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 154 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 155 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 156 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 158 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 159 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 160 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 163 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 164 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 165 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 168 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 169 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 172 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 173 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 174 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 176 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 177 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 178 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 182 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 186 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 190 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 192 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 195 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 196 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 200 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 205 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 209 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 214 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 216 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 219 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 220 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 223 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 224 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 227 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 229 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 232 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 233 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 234 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 237 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 242 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 244 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 249 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 251 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 253 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 258 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 263 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 267 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 271 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 272 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 275 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 280 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 281 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 282 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 284 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 285 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 289 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 290 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 291 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 293 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 295 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 299 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 300 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 302 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 303 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 304 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 307 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 308 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 309 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 311 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 312 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 313 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 316 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 321 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 324 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 325 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 329 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 333 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 337 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 338 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 339 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 341 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 342 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 343 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 346 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 347 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 350 := forall_lt_chunk a164 (by decide +kernel)
theorem a166 : A 355 := forall_lt_chunk a165 (by decide +kernel)
theorem a167 : A 357 := forall_lt_chunk a166 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 513) :=
  covered_of_runs (top_valid 513) paths_eq (by decide) (by decide)
    (fun i hi => a167 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part513
