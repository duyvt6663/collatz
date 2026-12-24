import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 45 of 52 (212 runs). -/

namespace Collatz.Floor36.Part045

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 24, 88, 56, 120, 68, 36, 100, 20, 84, 12, 76, 44, 108,
  28, 92, 60, 124, 34, 98, 18, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 14, 78, 46, 62, 126, 65,
  33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 45,
  109, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39,
  103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  354, 0, 377, 461, 489, 0, 0, 376, 363, 252, 0, 247, 452, 449, 0, 0, 580, 611, 375, 0, 347, 473,
  456, 0, 0, 363, 362, 248, 0, 264, 240, 270, 0, 345, 0, 361, 241, 270, 0, 0, 461, 453, 371, 0,
  384, 0, 261, 258, 354, 0, 356, 249, 250, 0, 0, 244, 249, 150, 0, 155, 260, 0, 258, 367, 357, 0,
  0, 364, 352, 469, 0, 468, 144, 172, 0, 0, 255, 251, 394, 0, 359, 246, 242, 0, 156, 164, 0, 0,
  238, 254, 253, 0, 244, 0, 241, 270, 362, 0, 363, 360, 373, 0, 0, 240, 242, 253, 0, 242, 160, 145,
  0, 0, 360, 358, 236, 0, 244, 462, 460, 0, 0, 379, 358, 0, 351, 361, 249, 0, 242, 249, 248, 0, 0,
  169, 157, 250, 0, 260, 0, 267, 271, 359, 0, 354, 265, 255, 0, 0, 351, 366, 445, 0, 445, 350, 368,
  0, 0, 286, 242, 454, 0, 447, 361, 358, 0, 0, 450, 475, 558, 0, 562, 356, 372, 0, 0, 443, 463,
  357, 0, 361, 250, 261, 0, 0, 453, 465, 357, 0, 347, 249, 245, 0, 0, 344, 385, 257, 0, 251, 365,
  354, 0, 0, 151, 161, 258, 0, 266, 262, 0, 283, 154, 163, 0, 245, 0, 266, 359, 359, 0, 0, 242,
  250, 450, 0, 463, 352, 375, 0, 0, 245, 253, 346, 0, 378, 547, 555, 0, 0, 461, 462, 480, 0, 448,
  374, 394, 0, 0, 474, 445, 355, 0, 367, 448, 468, 0, 0, 553, 552, 673, 0, 648, 561, 619, 0, 0,
  484, 444, 581, 0, 554, 355, 347, 0, 0, 237, 271, 243, 0, 256, 153, 163, 0, 0, 359, 356, 256, 0,
  255, 484, 445, 0, 0, 368, 347, 497, 0, 475, 550, 568, 0, 0, 372, 360, 479, 0, 510, 382, 359, 0,
  0, 253, 260, 450, 0, 466, 369, 352, 0]

theorem paths_eq : openPaths subDepth (top 45) = paths := by decide +kernel

theorem paths_len : paths.length = 106 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 45) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 9 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 12 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 13 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 17 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 18 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 21 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 22 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 25 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 27 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 31 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 35 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 37 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 41 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 42 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 46 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 48 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 51 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 56 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 60 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 63 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 67 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 69 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 71 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 76 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 78 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 81 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 85 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 90 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 95 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 98 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 100 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 104 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 108 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 113 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 116 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 118 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 121 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 124 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 126 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 130 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 135 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 140 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 143 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 145 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 150 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 152 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 154 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 158 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 161 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 162 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 166 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 167 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 168 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 170 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 171 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 175 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 176 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 177 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 180 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 184 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 185 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 186 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 189 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 193 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 195 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 198 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 202 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 206 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 209 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 213 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 216 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 220 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 222 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 224 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 225 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 229 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 231 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 234 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 235 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 238 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 239 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 240 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 242 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 243 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 247 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 248 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 251 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 252 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 256 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 257 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 258 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 260 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 261 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 262 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 265 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 266 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 267 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 269 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 270 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 274 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 278 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 283 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 285 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 288 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 289 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 292 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 294 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 296 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 297 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 298 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 301 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 303 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 305 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 306 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 310 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 312 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 314 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 315 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 318 := forall_lt_chunk a124 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 45) :=
  covered_of_runs (top_valid 45) paths_eq (by decide) (by decide)
    (fun i hi => a125 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part045
