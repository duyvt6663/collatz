import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 223 of 530 (238 runs). -/

namespace Collatz.Floor40.Part223

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 88, 56, 120, 100, 20, 52, 116, 12, 76, 108, 28,
  92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102,
  22, 86, 54, 118, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 105, 25, 89,
  57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19,
  83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111,
  31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  398, 0, 401, 526, 520, 0, 0, 324, 299, 394, 0, 404, 300, 330, 0, 0, 212, 210, 411, 0, 405, 293,
  295, 0, 0, 225, 223, 322, 0, 300, 316, 341, 0, 0, 404, 425, 214, 209, 0, 0, 306, 299, 220, 0,
  221, 201, 201, 0, 0, 234, 222, 199, 217, 0, 0, 306, 321, 199, 0, 205, 311, 323, 0, 208, 0, 215,
  198, 205, 0, 0, 309, 333, 307, 0, 308, 419, 402, 0, 0, 447, 426, 513, 0, 510, 524, 499, 0, 0,
  609, 612, 322, 0, 288, 406, 416, 0, 0, 520, 487, 434, 0, 400, 406, 430, 0, 0, 316, 296, 217, 0,
  207, 308, 313, 0, 0, 507, 485, 388, 0, 462, 411, 447, 0, 0, 303, 325, 214, 0, 211, 321, 305, 0,
  0, 307, 307, 429, 0, 412, 460, 412, 0, 0, 309, 310, 405, 0, 402, 543, 541, 0, 211, 206, 0, 0,
  311, 298, 414, 0, 405, 313, 309, 0, 0, 212, 200, 320, 0, 314, 297, 294, 0, 0, 399, 424, 315, 0,
  305, 209, 204, 0, 0, 396, 406, 520, 0, 488, 350, 315, 0, 0, 411, 408, 204, 0, 209, 310, 328, 0,
  209, 0, 219, 203, 201, 0, 0, 327, 314, 303, 0, 321, 423, 407, 0, 0, 228, 211, 306, 0, 305, 297,
  317, 0, 0, 438, 434, 409, 0, 439, 307, 308, 0, 0, 400, 404, 501, 0, 485, 495, 495, 0, 0, 417,
  415, 422, 0, 426, 301, 290, 0, 0, 520, 503, 417, 0, 415, 592, 589, 0, 0, 514, 549, 436, 0, 412,
  490, 502, 0, 0, 487, 503, 611, 0, 613, 620, 615, 0, 0, 529, 508, 591, 0, 599, 728, 728, 0, 0,
  299, 316, 425, 0, 423, 524, 500, 0, 0, 401, 404, 494, 0, 534, 607, 585, 0, 0, 508, 532, 408, 0,
  404, 504, 506, 0, 0, 399, 408, 418, 0, 428, 299, 304, 0, 0, 195, 211, 325, 0, 298, 314, 304, 0,
  0, 397, 411, 500, 0, 501, 613, 586, 0, 0, 519, 515, 403, 0, 408, 499, 492, 0, 0, 393, 404, 403,
  0, 417, 318, 324, 0]

theorem paths_eq : openPaths subDepth (top 223) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 223) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 9 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 12 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 18 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 20 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 22 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 27 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 30 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 34 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 35 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 37 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 57 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 61 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 84 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 85 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 88 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 89 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 90 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 93 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 94 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 97 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 98 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 99 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 101 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 102 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 103 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 107 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 111 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 115 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 116 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 117 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 119 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 120 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 121 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 129 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 133 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 135 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 137 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 138 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 139 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 143 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 146 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 147 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 151 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 155 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 158 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 160 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 165 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 168 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 176 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 181 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 182 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 183 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 185 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 186 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 190 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 191 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 194 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 196 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 201 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 206 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 209 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 211 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 215 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 218 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 220 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 224 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 225 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 227 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 229 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 233 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 234 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 236 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 237 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 238 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 241 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 242 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 243 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 245 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 247 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 250 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 251 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 252 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 254 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 255 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 256 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 259 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 260 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 261 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 263 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 264 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 265 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 268 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 269 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 270 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 272 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 273 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 274 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 277 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 278 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 279 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 281 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 282 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 283 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 286 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 288 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 290 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 291 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 292 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 295 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 296 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 297 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 299 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 300 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 301 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 304 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 305 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 306 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 308 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 309 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 310 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 313 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 314 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 315 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 317 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 319 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 324 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 327 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 331 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 332 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 333 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 335 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 336 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 337 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 340 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 341 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 342 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 344 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 345 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 346 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 349 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 351 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 353 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 355 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 357 := forall_lt_chunk a163 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 223) :=
  covered_of_runs (top_valid 223) paths_eq (by decide) (by decide)
    (fun i hi => a164 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part223
