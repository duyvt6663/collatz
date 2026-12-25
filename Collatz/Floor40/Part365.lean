import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 365 of 530 (238 runs). -/

namespace Collatz.Floor40.Part365

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 48, 112, 8, 40, 104, 88, 4, 68, 36, 100, 20, 84, 52, 116, 76, 44, 108, 28, 92,
  60, 124, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89,
  57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31,
  95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  217, 209, 0, 0, 316, 324, 198, 202, 0, 0, 240, 196, 330, 0, 312, 316, 301, 0, 0, 423, 417, 221,
  0, 198, 0, 196, 205, 321, 0, 298, 0, 218, 218, 0, 317, 302, 202, 0, 217, 415, 394, 0, 0, 353,
  303, 303, 0, 311, 404, 415, 0, 0, 501, 510, 418, 0, 435, 0, 218, 210, 314, 0, 318, 194, 201, 0,
  0, 307, 316, 415, 0, 427, 303, 316, 0, 0, 214, 208, 0, 221, 227, 304, 0, 301, 412, 406, 0, 0,
  297, 309, 210, 0, 203, 308, 313, 0, 0, 423, 424, 301, 0, 301, 422, 425, 0, 0, 497, 532, 331, 0,
  306, 406, 406, 0, 0, 305, 302, 199, 0, 247, 325, 301, 0, 0, 439, 409, 526, 0, 496, 415, 416, 0,
  0, 516, 486, 590, 0, 612, 523, 514, 0, 0, 412, 398, 532, 0, 492, 406, 396, 0, 0, 411, 405, 309,
  0, 302, 208, 201, 0, 0, 325, 308, 311, 0, 297, 419, 423, 0, 0, 502, 495, 460, 0, 424, 419, 407,
  0, 0, 315, 317, 512, 0, 531, 402, 451, 0, 0, 618, 604, 521, 0, 507, 400, 403, 0, 0, 321, 312,
  426, 0, 454, 510, 511, 0, 0, 314, 304, 410, 0, 421, 314, 301, 0, 0, 218, 223, 442, 0, 420, 497,
  504, 0, 0, 319, 303, 431, 0, 407, 293, 318, 0, 0, 203, 204, 407, 0, 419, 306, 319, 0, 0, 205,
  199, 313, 0, 294, 302, 333, 0, 0, 407, 436, 199, 203, 0, 0, 312, 297, 209, 0, 203, 522, 507, 0,
  0, 624, 604, 504, 0, 503, 433, 422, 0, 0, 484, 504, 408, 0, 417, 401, 428, 0, 0, 317, 332, 215,
  0, 201, 307, 296, 0, 0, 298, 297, 427, 0, 416, 401, 413, 0, 0, 298, 295, 414, 0, 438, 504, 512,
  0, 0, 638, 603, 515, 0, 516, 604, 618, 0, 0, 684, 696, 508, 0, 510, 620, 603, 0, 0, 504, 512,
  419, 0, 403, 542, 509, 0, 0, 611, 614, 535, 0, 495, 407, 414, 0, 0, 537, 515, 417, 0, 411, 433,
  394, 0, 0, 322, 289]

theorem paths_eq : openPaths subDepth (top 365) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 365) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 53 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 54 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 93 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 108 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 111 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 112 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 116 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 120 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 124 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 125 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 126 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 128 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 129 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 130 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 133 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 134 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 135 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 137 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 138 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 139 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 142 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 143 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 144 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 146 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 147 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 148 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 151 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 152 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 155 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 160 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 165 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 166 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 170 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 171 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 173 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 174 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 175 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 179 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 180 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 182 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 183 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 184 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 187 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 188 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 189 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 191 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 192 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 193 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 197 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 200 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 201 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 202 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 205 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 207 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 209 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 211 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 216 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 218 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 219 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 220 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 223 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 225 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 227 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 229 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 234 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 236 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 238 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 243 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 246 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 250 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 251 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 253 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 257 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 261 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 262 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 265 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 266 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 267 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 269 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 270 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 271 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 274 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 275 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 276 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 278 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 279 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 280 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 284 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 288 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 292 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 294 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 296 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 297 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 298 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 302 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 305 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 306 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 307 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 310 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 311 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 312 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 314 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 315 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 316 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 319 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 320 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 321 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 323 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 324 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 325 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 328 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 329 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 330 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 332 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 333 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 334 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 337 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 338 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 339 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 341 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 342 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 343 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 346 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 347 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 348 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 350 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 351 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 352 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 356 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 357 := forall_lt_chunk a163 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 365) :=
  covered_of_runs (top_valid 365) paths_eq (by decide) (by decide)
    (fun i hi => a164 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part365
