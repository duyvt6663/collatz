import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 526 of 530 (230 runs). -/

namespace Collatz.Floor40.Part526

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 56, 120, 12, 76, 44, 28, 92, 60, 124, 2, 66,
  34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54, 118, 46,
  110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 25, 89, 57, 121, 5, 69, 37, 101,
  21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43,
  107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  510, 0, 498, 407, 425, 0, 0, 416, 393, 304, 0, 313, 215, 221, 0, 0, 294, 324, 322, 0, 302, 421,
  421, 0, 0, 309, 336, 224, 0, 215, 411, 422, 0, 0, 363, 297, 210, 0, 199, 0, 202, 212, 298, 0,
  380, 311, 0, 318, 216, 217, 0, 0, 205, 204, 307, 307, 0, 0, 207, 213, 412, 0, 421, 315, 300, 0,
  0, 489, 496, 402, 0, 426, 599, 611, 0, 0, 516, 487, 403, 0, 408, 304, 300, 0, 0, 401, 416, 491,
  0, 502, 311, 319, 0, 0, 408, 434, 314, 0, 313, 204, 211, 0, 0, 399, 403, 489, 0, 525, 319, 318,
  0, 0, 403, 417, 337, 0, 293, 203, 201, 0, 0, 430, 411, 315, 0, 321, 310, 320, 0, 0, 402, 415,
  489, 0, 517, 413, 406, 0, 312, 321, 0, 0, 218, 194, 319, 0, 292, 454, 408, 0, 0, 295, 307, 208,
  0, 206, 420, 402, 0, 0, 303, 313, 220, 0, 208, 298, 296, 0, 0, 498, 487, 394, 0, 393, 422, 464,
  0, 0, 307, 320, 302, 0, 298, 206, 215, 0, 0, 218, 209, 309, 296, 0, 0, 212, 218, 402, 0, 413,
  313, 314, 0, 0, 306, 305, 209, 0, 212, 432, 427, 0, 0, 298, 326, 309, 0, 295, 435, 409, 0, 0,
  520, 484, 418, 0, 393, 405, 411, 0, 0, 498, 512, 318, 0, 323, 436, 404, 0, 0, 416, 405, 516, 0,
  501, 552, 514, 0, 0, 650, 607, 502, 0, 536, 396, 410, 0, 0, 619, 612, 512, 0, 502, 526, 499, 0,
  0, 629, 610, 698, 0, 697, 594, 594, 0, 0, 416, 413, 322, 0, 298, 419, 408, 0, 0, 519, 516, 617,
  0, 578, 546, 490, 0, 0, 409, 421, 511, 0, 507, 399, 409, 0, 0, 514, 483, 317, 0, 309, 411, 435,
  0, 0, 307, 309, 226, 0, 226, 415, 423, 0, 0, 316, 310, 589, 0, 605, 491, 516, 0, 0, 406, 408,
  511, 0, 495, 411, 419, 0, 0, 494, 509, 329, 0, 312, 421, 414, 0]

theorem paths_eq : openPaths subDepth (top 526) = paths := by decide +kernel

theorem paths_len : paths.length = 115 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 526) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 4 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 30 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 31 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 35 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 69 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 71 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 72 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 73 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 76 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 77 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 78 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 80 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 82 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 86 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 87 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 89 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 90 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 94 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 95 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 98 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 103 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 104 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 105 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 107 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 108 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 112 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 113 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 116 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 121 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 122 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 127 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 131 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 132 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 134 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 135 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 136 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 139 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 144 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 147 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 152 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 156 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 157 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 161 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 165 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 170 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 171 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 174 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 175 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 179 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 182 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 187 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 190 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 195 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 197 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 199 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 203 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 207 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 208 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 212 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 215 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 217 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 220 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 221 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 222 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 224 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 226 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 229 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 230 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 231 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 234 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 235 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 238 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 239 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 240 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 242 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 243 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 244 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 247 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 248 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 249 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 251 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 252 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 253 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 256 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 257 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 258 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 260 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 261 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 262 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 265 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 266 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 267 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 269 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 270 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 271 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 274 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 275 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 278 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 280 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 283 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 284 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 285 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 287 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 288 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 289 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 292 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 293 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 294 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 296 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 297 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 298 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 301 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 302 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 305 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 307 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 311 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 315 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 316 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 320 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 321 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 323 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 324 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 325 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 328 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 329 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 330 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 332 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 333 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 334 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 337 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 338 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 339 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 342 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 343 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 345 := forall_lt_chunk a156 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 526) :=
  covered_of_runs (top_valid 526) paths_eq (by decide) (by decide)
    (fun i hi => a157 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part526
