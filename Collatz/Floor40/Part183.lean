import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 183 of 530 (230 runs). -/

namespace Collatz.Floor40.Part183

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 60, 124, 2, 66,
  34, 98, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46,
  110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37,
  101, 21, 85, 53, 117, 13, 77, 45, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43,
  107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  329, 310, 0, 0, 407, 427, 306, 0, 313, 206, 216, 0, 0, 304, 328, 212, 0, 207, 199, 203, 0, 0,
  535, 507, 414, 0, 420, 447, 453, 0, 0, 315, 322, 208, 0, 200, 307, 307, 0, 0, 307, 306, 407, 0,
  419, 305, 325, 0, 0, 206, 211, 404, 0, 406, 329, 314, 0, 0, 204, 204, 216, 213, 0, 0, 309, 314,
  205, 0, 211, 317, 310, 0, 0, 317, 317, 398, 0, 400, 327, 0, 301, 196, 192, 0, 0, 304, 308, 201,
  0, 206, 402, 402, 0, 0, 315, 335, 300, 0, 297, 416, 416, 0, 0, 518, 499, 414, 0, 416, 506, 511,
  0, 0, 435, 408, 575, 0, 599, 536, 491, 0, 0, 444, 412, 310, 0, 308, 419, 421, 0, 0, 521, 489,
  300, 0, 306, 400, 413, 0, 0, 308, 313, 198, 0, 209, 402, 405, 0, 0, 520, 509, 300, 0, 313, 393,
  450, 0, 0, 599, 594, 517, 0, 524, 409, 408, 0, 0, 496, 499, 402, 0, 408, 483, 502, 0, 0, 315,
  302, 416, 0, 396, 301, 320, 0, 0, 204, 195, 396, 0, 443, 311, 319, 0, 0, 333, 311, 410, 0, 419,
  493, 503, 0, 0, 447, 418, 421, 0, 416, 301, 297, 0, 0, 221, 208, 320, 0, 302, 523, 532, 0, 0,
  398, 417, 395, 0, 425, 309, 301, 0, 0, 308, 300, 204, 0, 222, 207, 201, 0, 312, 0, 325, 200, 218,
  0, 0, 394, 412, 294, 0, 310, 428, 422, 0, 0, 315, 294, 406, 0, 407, 541, 502, 0, 0, 617, 607,
  510, 0, 518, 421, 411, 0, 0, 495, 490, 431, 0, 402, 500, 530, 0, 0, 313, 307, 438, 0, 428, 300,
  291, 0, 0, 214, 220, 418, 0, 409, 309, 291, 0, 0, 499, 537, 412, 0, 402, 624, 667, 0, 0, 503,
  526, 502, 0, 499, 591, 621, 0, 0, 729, 727, 577, 0, 586, 425, 408, 0, 0, 332, 288, 404, 0, 444,
  486, 509, 0, 0, 619, 619, 531, 0, 508, 408, 418, 0, 0, 508, 484]

theorem paths_eq : openPaths subDepth (top 183) = paths := by decide +kernel

theorem paths_len : paths.length = 115 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 183) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 24 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 26 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 27 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 28 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 32 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 36 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 55 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 60 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 69 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 86 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 90 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 91 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 95 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 103 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 104 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 105 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 107 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 108 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 109 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 112 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 113 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 114 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 116 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 117 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 118 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 121 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 122 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 125 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 127 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 130 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 131 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 134 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 136 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 140 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 144 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 145 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 148 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 149 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 150 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 153 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 154 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 157 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 158 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 159 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 161 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 162 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 163 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 166 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 167 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 168 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 170 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 171 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 172 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 175 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 177 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 179 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 181 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 186 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 188 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 190 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 194 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 197 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 198 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 199 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 202 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 203 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 204 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 206 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 208 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 213 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 216 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 217 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 220 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 221 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 222 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 224 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 226 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 230 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 234 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 239 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 244 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 245 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 248 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 250 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 254 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 257 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 258 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 259 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 262 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 263 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 264 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 266 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 267 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 268 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 271 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 272 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 273 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 275 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 276 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 277 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 280 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 282 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 284 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 286 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 291 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 293 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 295 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 299 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 300 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 302 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 303 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 304 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 307 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 308 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 309 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 311 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 312 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 313 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 316 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 317 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 318 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 320 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 321 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 322 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 326 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 329 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 330 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 331 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 334 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 335 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 336 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 338 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 339 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 340 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 343 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 344 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 345 := forall_lt_chunk a156 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 183) :=
  covered_of_runs (top_valid 183) paths_eq (by decide) (by decide)
    (fun i hi => a157 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part183
