import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 448 of 530 (238 runs). -/

namespace Collatz.Floor40.Part448

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  409, 0, 397, 304, 313, 0, 0, 413, 399, 502, 0, 496, 311, 302, 0, 0, 419, 422, 303, 0, 295, 207,
  202, 0, 0, 505, 567, 417, 0, 415, 640, 584, 0, 0, 516, 491, 398, 0, 402, 314, 312, 0, 0, 401,
  408, 485, 0, 510, 199, 220, 0, 0, 312, 309, 326, 0, 320, 399, 422, 0, 225, 0, 209, 299, 293, 0,
  0, 211, 219, 299, 0, 306, 226, 210, 0, 0, 412, 409, 320, 0, 308, 322, 294, 0, 0, 397, 423, 489,
  0, 523, 399, 399, 0, 0, 308, 296, 409, 0, 408, 311, 310, 0, 0, 197, 209, 320, 0, 314, 210, 222,
  0, 0, 204, 205, 218, 0, 208, 309, 321, 0, 0, 207, 227, 508, 0, 515, 419, 419, 0, 0, 412, 408,
  310, 0, 294, 200, 218, 0, 0, 322, 330, 301, 0, 306, 408, 398, 0, 0, 309, 309, 214, 0, 236, 418,
  422, 0, 0, 307, 303, 215, 0, 223, 0, 218, 216, 310, 0, 303, 489, 498, 0, 0, 452, 421, 603, 0,
  597, 514, 508, 0, 0, 414, 431, 312, 0, 318, 413, 399, 0, 0, 523, 489, 495, 0, 527, 401, 442, 0,
  0, 590, 614, 515, 0, 505, 520, 495, 0, 0, 604, 600, 702, 0, 701, 619, 614, 0, 0, 415, 413, 292,
  0, 338, 430, 423, 0, 0, 494, 518, 624, 0, 599, 511, 494, 0, 0, 410, 433, 499, 0, 519, 405, 407,
  0, 0, 498, 500, 319, 0, 301, 416, 404, 0, 0, 310, 300, 212, 0, 217, 418, 425, 0, 0, 320, 307,
  597, 0, 589, 498, 533, 0, 0, 414, 433, 509, 0, 485, 394, 399, 0, 0, 514, 510, 314, 0, 313, 413,
  423, 0, 0, 302, 308, 221, 0, 211, 415, 422, 0, 0, 330, 329, 339, 0, 309, 404, 413, 0, 0, 507,
  509, 438, 0, 408, 405, 445, 0, 0, 318, 309, 222, 0, 216, 312, 304, 0, 0, 502, 500, 432, 0, 410,
  423, 445, 0, 0, 332, 305, 311, 0, 317, 203, 229, 0, 0, 219, 207, 308, 316, 0, 0, 222, 219, 402,
  0, 412, 298, 322, 0]

theorem paths_eq : openPaths subDepth (top 448) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 448) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 9 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 11 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 12 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 17 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 25 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 27 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 30 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 31 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 34 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 35 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 36 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 39 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 43 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 44 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 45 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 47 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 49 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 53 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 56 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 58 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 62 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 64 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 69 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 72 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 76 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 77 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 80 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 82 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 86 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 87 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 89 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 90 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 94 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 96 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 98 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 100 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 105 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 108 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 113 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 117 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 121 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 123 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 126 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 127 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 130 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 131 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 134 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 139 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 141 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 144 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 145 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 149 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 153 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 154 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 158 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 174 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 176 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 177 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 178 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 181 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 182 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 185 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 187 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 190 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 191 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 192 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 194 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 195 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 196 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 199 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 200 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 201 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 203 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 204 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 205 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 208 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 209 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 210 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 212 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 213 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 214 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 217 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 218 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 221 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 223 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 226 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 227 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 228 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 230 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 231 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 232 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 235 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 236 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 237 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 239 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 240 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 241 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 244 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 245 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 246 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 249 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 250 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 254 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 258 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 259 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 263 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 264 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 266 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 267 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 268 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 271 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 272 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 273 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 275 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 276 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 280 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 281 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 282 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 285 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 286 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 290 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 294 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 295 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 299 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 302 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 304 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 307 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 308 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 309 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 311 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 312 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 313 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 317 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 321 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 325 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 326 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 327 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 329 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 330 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 331 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 335 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 338 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 343 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 346 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 351 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 353 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 355 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 357 := forall_lt_chunk a160 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 448) :=
  covered_of_runs (top_valid 448) paths_eq (by decide) (by decide)
    (fun i hi => a161 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part448
