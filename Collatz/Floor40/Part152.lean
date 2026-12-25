import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 152 of 530 (238 runs). -/

namespace Collatz.Floor40.Part152

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58,
  122, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 126, 1, 33, 97, 17, 81, 49, 113,
  9, 73, 41, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 29, 93, 61, 125, 3, 67, 19, 83, 51,
  115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  445, 412, 0, 0, 515, 534, 323, 0, 328, 434, 407, 0, 0, 414, 443, 499, 0, 505, 509, 489, 0, 0,
  613, 592, 678, 0, 726, 578, 599, 0, 0, 590, 625, 527, 0, 498, 408, 443, 0, 0, 512, 497, 506, 0,
  496, 618, 616, 0, 0, 410, 417, 509, 0, 485, 492, 493, 0, 0, 611, 615, 312, 0, 299, 399, 409, 0,
  0, 522, 506, 405, 0, 418, 416, 435, 0, 0, 305, 302, 207, 0, 226, 303, 302, 0, 0, 499, 522, 394,
  0, 399, 408, 420, 0, 0, 308, 305, 325, 0, 301, 409, 411, 0, 0, 514, 506, 411, 0, 405, 527, 497,
  0, 0, 600, 590, 500, 0, 490, 403, 407, 0, 0, 514, 516, 404, 0, 419, 411, 413, 0, 0, 314, 334,
  211, 0, 203, 316, 320, 0, 0, 316, 314, 433, 0, 426, 405, 422, 0, 0, 301, 336, 411, 0, 393, 503,
  529, 0, 0, 306, 316, 422, 0, 423, 298, 328, 0, 0, 219, 218, 393, 0, 405, 318, 311, 0, 0, 203,
  201, 297, 0, 302, 210, 218, 0, 0, 306, 318, 203, 210, 0, 0, 218, 214, 208, 199, 0, 0, 312, 315,
  401, 0, 450, 304, 305, 0, 0, 203, 206, 299, 0, 318, 322, 293, 0, 0, 223, 210, 212, 0, 195, 0,
  224, 200, 295, 0, 309, 446, 423, 0, 0, 299, 308, 208, 0, 208, 400, 424, 0, 0, 550, 490, 314, 0,
  300, 417, 403, 0, 0, 222, 217, 297, 0, 301, 0, 208, 207, 216, 0, 210, 302, 309, 0, 0, 307, 304,
  412, 0, 444, 312, 307, 0, 0, 213, 215, 0, 346, 300, 205, 0, 220, 438, 432, 0, 0, 322, 315, 533,
  0, 505, 407, 410, 0, 0, 392, 403, 300, 0, 298, 200, 206, 0, 0, 312, 315, 334, 0, 329, 405, 421,
  0, 0, 409, 421, 494, 0, 516, 312, 298, 0, 0, 446, 431, 428, 0, 409, 502, 502, 0, 0, 492, 519,
  632, 0, 616, 310, 300, 0, 0, 412, 405, 510, 0, 495, 400, 415, 0, 0, 408, 404, 326, 0, 317, 212,
  267, 0, 0, 308, 297]

theorem paths_eq : openPaths subDepth (top 152) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 152) paths groups i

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
theorem a16 : A 26 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 27 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 28 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 31 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 32 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 33 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 35 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 36 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 37 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 40 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 41 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 42 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 44 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 45 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 46 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 49 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 50 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 51 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 53 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 54 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 55 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 58 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 59 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 60 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 63 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 64 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 67 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 68 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 69 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 71 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 72 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 73 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 77 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 81 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 85 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 86 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 87 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 90 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 91 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 95 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 98 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 100 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 103 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 104 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 105 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 107 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 108 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 109 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 112 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 113 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 114 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 116 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 117 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 118 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 121 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 122 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 123 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 125 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 126 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 127 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 131 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 135 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 139 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 141 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 143 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 144 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 145 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 149 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 152 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 153 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 154 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 157 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 159 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 161 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 163 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 168 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 171 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 175 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 179 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 184 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 186 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 191 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 196 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 198 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 200 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 202 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 207 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 210 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 214 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 218 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 222 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 225 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 226 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 230 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 234 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 235 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 238 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 239 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 240 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 243 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 244 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 248 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 251 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 255 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 259 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 263 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 266 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 268 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 274 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 276 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 279 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 280 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 284 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 285 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 287 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 288 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 289 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 292 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 294 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 298 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 302 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 305 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 307 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 310 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 311 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 312 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 314 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 315 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 319 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 320 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 321 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 323 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 324 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 325 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 328 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 329 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 330 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 332 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 333 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 337 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 338 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 339 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 341 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 342 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 343 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 346 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 347 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 350 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 355 := forall_lt_chunk a163 (by decide +kernel)
theorem a165 : A 357 := forall_lt_chunk a164 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 152) :=
  covered_of_runs (top_valid 152) paths_eq (by decide) (by decide)
    (fun i hi => a165 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part152
