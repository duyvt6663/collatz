import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 196 of 530 (238 runs). -/

namespace Collatz.Floor40.Part196

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 20, 84, 52, 116, 12, 76,
  44, 108, 28, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 106, 58, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31,
  95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  206, 220, 0, 0, 311, 303, 301, 0, 301, 414, 408, 0, 0, 409, 412, 297, 0, 301, 419, 413, 0, 0,
  499, 490, 508, 0, 500, 453, 427, 0, 0, 432, 404, 323, 0, 317, 500, 504, 0, 0, 404, 402, 617, 0,
  604, 520, 510, 0, 0, 206, 223, 344, 0, 308, 228, 0, 196, 315, 325, 0, 0, 299, 302, 409, 0, 415,
  401, 415, 0, 0, 520, 499, 305, 0, 300, 418, 409, 0, 0, 301, 298, 215, 0, 216, 425, 426, 0, 0,
  310, 299, 211, 204, 0, 0, 311, 337, 204, 0, 202, 300, 358, 0, 0, 433, 420, 343, 0, 336, 208, 218,
  0, 0, 266, 198, 318, 0, 283, 0, 216, 201, 0, 206, 222, 414, 418, 0, 0, 309, 308, 228, 0, 210,
  312, 305, 0, 0, 511, 507, 406, 0, 419, 448, 428, 0, 0, 309, 300, 306, 0, 316, 218, 200, 0, 0,
  204, 207, 333, 319, 0, 0, 205, 202, 421, 0, 402, 310, 304, 0, 0, 495, 502, 412, 0, 423, 407, 410,
  0, 0, 362, 306, 513, 0, 496, 420, 417, 0, 0, 581, 600, 520, 0, 532, 625, 609, 0, 0, 681, 700,
  526, 0, 504, 605, 593, 0, 0, 533, 525, 411, 0, 430, 593, 594, 0, 0, 518, 505, 508, 0, 490, 414,
  410, 0, 0, 607, 683, 569, 0, 533, 405, 406, 0, 0, 339, 298, 416, 0, 424, 499, 502, 0, 0, 316,
  319, 408, 0, 416, 302, 318, 0, 0, 199, 242, 409, 0, 414, 510, 511, 0, 0, 310, 298, 419, 0, 417,
  395, 433, 0, 0, 310, 323, 423, 0, 409, 487, 498, 0, 0, 598, 614, 507, 0, 505, 423, 412, 0, 0,
  511, 520, 415, 0, 399, 511, 498, 0, 0, 302, 322, 404, 0, 436, 301, 315, 0, 0, 212, 204, 421, 0,
  427, 310, 289, 0, 0, 314, 306, 403, 0, 419, 516, 515, 0, 0, 432, 430, 411, 0, 411, 323, 304, 0,
  0, 202, 220, 290, 0, 303, 319, 328, 0, 0, 439, 396, 300, 0, 296, 211, 224, 0, 0, 305, 307, 207,
  0, 204, 211, 214, 0]

theorem paths_eq : openPaths subDepth (top 196) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 196) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 19 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 22 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 23 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 27 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 28 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 31 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 32 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 35 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 36 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 37 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 40 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 41 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 42 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 44 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 45 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 46 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 50 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 53 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 57 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 61 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 63 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 65 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 66 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 67 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 70 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 71 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 72 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 75 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 76 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 80 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 84 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 85 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 89 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 94 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 96 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 100 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 104 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 107 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 112 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 116 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 121 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 123 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 124 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 128 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 132 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 136 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 137 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 138 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 140 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 141 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 142 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 146 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 149 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 154 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 157 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 162 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 164 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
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
theorem a83 : A 196 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 197 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 198 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 200 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 201 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 202 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 205 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 206 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 207 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 209 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 210 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 211 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 214 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 215 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 216 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 218 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 219 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 220 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 223 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 224 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 225 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 227 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 228 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 229 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 233 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 236 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 237 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 238 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 241 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 243 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 245 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 247 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 252 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 254 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 255 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 256 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 259 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 261 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 263 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 264 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 265 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 269 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 272 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 273 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 274 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 277 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 278 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 279 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 281 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 282 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 283 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 286 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 287 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 288 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 290 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 291 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 292 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 296 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 299 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 301 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 306 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 308 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 310 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 314 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 317 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 318 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 319 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 322 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 323 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 324 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 326 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 328 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 333 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 336 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 340 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 341 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 344 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 349 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 351 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 355 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 357 := forall_lt_chunk a162 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 196) :=
  covered_of_runs (top_valid 196) paths_eq (by decide) (by decide)
    (fun i hi => a163 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part196
