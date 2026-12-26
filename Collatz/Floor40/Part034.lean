import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 34 of 530 (238 runs). -/

namespace Collatz.Floor40.Part034

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49,
  113, 9, 73, 41, 105, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61,
  125, 3, 67, 35, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55,
  95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  414, 0, 399, 505, 512, 0, 0, 294, 310, 398, 0, 433, 302, 292, 0, 0, 205, 231, 417, 0, 422, 299,
  305, 0, 0, 608, 597, 499, 0, 539, 426, 425, 0, 0, 506, 497, 400, 0, 416, 513, 490, 0, 0, 324,
  293, 422, 0, 414, 312, 304, 0, 0, 438, 410, 299, 0, 297, 204, 220, 0, 0, 313, 329, 201, 0, 208,
  205, 203, 0, 406, 0, 421, 305, 305, 0, 0, 213, 217, 292, 0, 304, 534, 519, 0, 0, 408, 417, 439,
  0, 405, 321, 321, 0, 0, 305, 303, 430, 0, 409, 305, 298, 0, 0, 201, 214, 435, 0, 413, 495, 501,
  0, 0, 305, 295, 404, 0, 416, 401, 403, 0, 0, 311, 302, 444, 0, 432, 495, 493, 0, 0, 617, 589,
  508, 0, 503, 420, 432, 0, 0, 517, 499, 570, 0, 497, 416, 435, 0, 0, 624, 624, 485, 0, 524, 413,
  411, 0, 0, 307, 315, 423, 0, 415, 488, 516, 0, 0, 555, 502, 409, 0, 407, 648, 608, 0, 0, 513,
  497, 510, 0, 516, 618, 599, 0, 0, 701, 680, 631, 0, 597, 404, 402, 0, 0, 515, 499, 311, 0, 324,
  406, 416, 0, 0, 297, 299, 201, 0, 212, 422, 422, 0, 0, 304, 302, 218, 0, 219, 323, 316, 0, 0,
  296, 300, 405, 0, 413, 0, 209, 214, 305, 0, 322, 197, 213, 0, 0, 424, 415, 298, 0, 299, 414, 427,
  0, 0, 533, 495, 309, 0, 325, 445, 431, 0, 0, 323, 298, 218, 0, 210, 488, 485, 0, 0, 416, 414,
  605, 0, 592, 521, 491, 0, 0, 421, 431, 294, 0, 306, 444, 435, 0, 0, 515, 520, 313, 0, 304, 215,
  197, 0, 0, 204, 219, 311, 314, 0, 0, 201, 206, 418, 0, 400, 344, 296, 0, 0, 498, 523, 473, 0,
  407, 424, 423, 0, 0, 308, 303, 202, 0, 209, 300, 315, 0, 0, 313, 313, 399, 0, 422, 313, 312, 0,
  0, 444, 426, 319, 0, 310, 206, 234, 0, 0, 304, 314, 212, 0, 218, 199, 202, 0, 0, 220, 211, 308,
  0, 302, 205, 203, 0]

theorem paths_eq : openPaths subDepth (top 34) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 34) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 4 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 9 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 13 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 26 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 27 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 29 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 30 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 31 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 34 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 35 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 36 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 38 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 39 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 40 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 43 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 45 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 47 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 49 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 53 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 56 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 61 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 63 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 67 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 71 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 73 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 78 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 81 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 82 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 85 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 86 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 87 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 89 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 91 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 95 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 98 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 100 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 105 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 107 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 108 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 109 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 112 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 114 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 116 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 117 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 118 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 122 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 125 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 126 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 127 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 130 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 131 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 132 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 134 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 135 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 136 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 139 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 140 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 141 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 143 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 144 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 145 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 148 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 149 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 150 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 152 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 153 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 154 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 158 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 161 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 162 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 163 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 166 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 167 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 168 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 170 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 171 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 172 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 175 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 176 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 177 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 179 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 180 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 181 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 184 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 185 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 186 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 188 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 189 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 190 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 193 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 194 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 195 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 198 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 199 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 203 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 207 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 208 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 212 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 216 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 220 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 222 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 224 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 227 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 230 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 235 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 236 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 239 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 241 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 244 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 245 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 246 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 249 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 250 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 254 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 258 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 259 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 262 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 263 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 264 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 266 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 267 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 268 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 271 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 272 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 275 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 277 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 280 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 281 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 282 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 285 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 290 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 292 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 297 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 299 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 301 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 305 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 306 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 308 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 309 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 310 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 314 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 318 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 322 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 324 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 326 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 328 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 332 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 335 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 340 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 342 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 346 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 351 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 354 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 357 := forall_lt_chunk a161 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 34) :=
  covered_of_runs (top_valid 34) paths_eq (by decide) (by decide)
    (fun i hi => a162 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part034
