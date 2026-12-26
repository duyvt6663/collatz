import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 35 of 530 (230 runs). -/

namespace Collatz.Floor40.Part035

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49,
  113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 19, 83, 115, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 430, 425, 297, 0, 301, 203, 201, 0, 0, 311, 313, 206, 0, 199, 319, 295, 0, 218, 0, 222, 309,
  299, 0, 0, 408, 426, 300, 0, 344, 212, 210, 0, 0, 400, 398, 498, 0, 515, 313, 303, 0, 0, 441,
  417, 492, 0, 534, 583, 613, 0, 0, 498, 536, 405, 0, 410, 506, 540, 0, 0, 413, 422, 419, 0, 413,
  305, 293, 0, 0, 213, 222, 315, 0, 309, 323, 307, 0, 0, 434, 407, 407, 0, 417, 306, 296, 0, 0,
  413, 419, 500, 0, 512, 426, 454, 0, 0, 513, 497, 511, 0, 511, 619, 644, 0, 0, 355, 325, 394, 0,
  414, 517, 519, 0, 0, 430, 406, 442, 0, 399, 509, 512, 0, 0, 495, 496, 606, 0, 656, 611, 592, 0,
  0, 506, 508, 596, 0, 627, 721, 698, 0, 0, 320, 304, 414, 0, 414, 515, 507, 0, 0, 412, 441, 508,
  0, 522, 594, 643, 0, 0, 511, 528, 410, 0, 419, 506, 529, 0, 0, 395, 409, 405, 0, 419, 311, 318,
  0, 0, 217, 205, 310, 0, 310, 315, 355, 0, 0, 421, 410, 313, 0, 312, 418, 424, 0, 0, 490, 499,
  437, 0, 420, 418, 410, 0, 0, 293, 300, 218, 0, 224, 323, 302, 0, 0, 422, 402, 490, 0, 493, 515,
  543, 0, 0, 578, 601, 314, 0, 317, 394, 418, 0, 0, 496, 498, 408, 0, 407, 293, 296, 0, 0, 204,
  208, 437, 0, 419, 321, 314, 0, 218, 197, 0, 0, 311, 306, 213, 0, 202, 315, 321, 0, 0, 313, 298,
  404, 0, 402, 431, 403, 0, 0, 303, 322, 403, 0, 414, 511, 507, 0, 0, 415, 405, 314, 0, 307, 207,
  229, 0, 0, 312, 307, 205, 0, 211, 305, 308, 0, 225, 0, 198, 428, 0, 429, 527, 507, 0, 0, 302,
  327, 404, 0, 410, 314, 306, 0, 0, 204, 198, 412, 0, 423, 292, 338, 0, 0, 224, 219, 324, 0, 305,
  306, 308, 0, 0, 412, 433, 202, 207, 0, 0, 337, 314, 207, 0, 200]

theorem paths_eq : openPaths subDepth (top 35) = paths := by decide +kernel

theorem paths_len : paths.length = 115 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 35) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 43 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 44 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 48 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 49 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 52 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 53 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 54 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 56 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 57 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 58 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 61 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 62 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 63 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 65 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 67 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 72 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 75 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 79 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 80 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 81 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 83 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 85 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 89 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 90 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 92 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 93 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 94 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 97 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 98 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 99 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 101 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 102 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 103 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 106 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 108 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 110 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 111 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 112 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 115 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 116 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 117 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 119 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 120 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 121 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 124 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 125 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 126 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 128 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 129 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 130 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 133 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 134 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 135 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 137 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 138 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 139 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 142 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 144 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 146 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 147 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 148 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 151 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 152 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 153 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 155 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 156 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 157 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 160 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 161 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 162 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 164 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 165 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 166 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 169 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 170 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 171 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 173 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 175 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 180 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 183 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 187 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 188 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 191 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 193 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 196 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 197 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 198 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 200 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 201 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 202 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 206 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 210 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 214 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 215 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 216 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 218 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 219 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 220 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 223 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 224 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 225 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 228 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 229 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 232 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 233 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 234 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 236 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 238 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 243 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 245 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 247 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 253 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 255 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 259 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 263 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 266 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 267 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 268 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 272 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 275 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 276 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 277 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 280 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 281 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 284 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 289 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 291 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 295 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 300 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 302 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 303 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 304 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 307 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 309 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 311 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 313 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 318 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 320 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 322 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 327 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 330 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 334 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 335 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 337 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 341 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 345 := forall_lt_chunk a160 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 35) :=
  covered_of_runs (top_valid 35) paths_eq (by decide) (by decide)
    (fun i hi => a161 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part035
