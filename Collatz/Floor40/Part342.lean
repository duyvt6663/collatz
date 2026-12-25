import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 342 of 530 (238 runs). -/

namespace Collatz.Floor40.Part342

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 112, 104, 24, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108,
  92, 60, 124, 2, 66, 34, 98, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25,
  89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19,
  83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111,
  31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  420, 0, 405, 313, 310, 0, 0, 223, 213, 363, 0, 311, 208, 212, 0, 0, 307, 304, 214, 213, 0, 0,
  206, 204, 217, 0, 209, 0, 208, 211, 307, 0, 336, 409, 401, 0, 0, 516, 490, 294, 0, 305, 407, 399,
  0, 0, 304, 311, 211, 0, 235, 418, 422, 0, 0, 314, 312, 217, 0, 217, 310, 323, 0, 0, 319, 342,
  484, 0, 412, 0, 212, 199, 309, 0, 306, 240, 213, 0, 0, 310, 329, 197, 0, 233, 406, 411, 0, 0,
  349, 300, 0, 219, 205, 313, 0, 306, 205, 211, 0, 0, 312, 293, 315, 0, 346, 415, 404, 0, 0, 411,
  418, 303, 0, 317, 416, 415, 0, 0, 514, 496, 425, 0, 410, 518, 535, 0, 0, 488, 521, 582, 0, 593,
  318, 319, 0, 0, 410, 432, 513, 0, 497, 398, 418, 0, 0, 402, 433, 317, 0, 322, 206, 198, 0, 0,
  307, 306, 505, 0, 520, 407, 443, 0, 0, 422, 405, 317, 0, 312, 501, 510, 0, 0, 602, 575, 514, 0,
  530, 416, 413, 0, 0, 512, 490, 411, 0, 410, 409, 421, 0, 0, 309, 301, 204, 0, 198, 322, 308, 0,
  0, 297, 320, 416, 0, 419, 409, 422, 0, 0, 291, 336, 430, 0, 423, 506, 524, 0, 0, 312, 305, 420,
  0, 441, 333, 314, 0, 0, 217, 211, 407, 0, 433, 535, 504, 0, 0, 301, 316, 397, 0, 421, 205, 206,
  0, 0, 295, 306, 220, 228, 0, 0, 205, 213, 333, 0, 313, 297, 304, 0, 0, 403, 439, 296, 0, 344,
  413, 410, 0, 0, 508, 521, 403, 0, 391, 506, 518, 0, 0, 633, 613, 497, 0, 537, 422, 444, 0, 0,
  499, 494, 420, 0, 412, 403, 411, 0, 0, 314, 310, 210, 0, 221, 318, 323, 0, 0, 302, 309, 437, 0,
  435, 401, 406, 0, 0, 511, 499, 504, 0, 512, 600, 598, 0, 0, 597, 594, 532, 0, 515, 594, 591, 0,
  0, 713, 706, 308, 0, 304, 400, 417, 0, 0, 504, 502, 401, 0, 402, 513, 483, 0, 0, 590, 613, 508,
  0, 497, 419, 398, 0]

theorem paths_eq : openPaths subDepth (top 342) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 342) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 41 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 43 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 47 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 51 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 52 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 60 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 64 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 93 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 110 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 113 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 115 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 118 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 119 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 120 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 122 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 123 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 124 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 127 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 128 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 129 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 131 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 132 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 136 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 137 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 138 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 140 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 141 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 142 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 145 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 146 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 149 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 154 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 156 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 158 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 159 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 160 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 164 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 168 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 169 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 172 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 173 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 174 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 176 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 177 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 178 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 181 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 182 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 183 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 185 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 186 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 187 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 191 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 195 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 199 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 201 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 203 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 204 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 205 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 209 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 212 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 213 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 214 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 217 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 219 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 221 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 223 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 228 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 230 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 231 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 232 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 235 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 237 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 239 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 241 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 245 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 250 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 254 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 256 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 260 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 263 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 265 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 268 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 269 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 270 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 273 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 274 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 277 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 278 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 279 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 281 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 282 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 283 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 286 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 287 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 288 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 290 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 291 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 292 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 296 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 300 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 304 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 306 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 308 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 309 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 310 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 313 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 314 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 315 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 317 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 318 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 319 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 322 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 323 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 324 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 326 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 327 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 328 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 331 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 332 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 333 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 336 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 337 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 340 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 341 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 342 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 344 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 345 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 346 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 349 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 350 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 351 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 353 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 354 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 355 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 357 := forall_lt_chunk a163 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 342) :=
  covered_of_runs (top_valid 342) paths_eq (by decide) (by decide)
    (fun i hi => a164 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part342
