import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 49 of 52 (212 runs). -/

namespace Collatz.Floor36.Part049

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 96, 16, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 116, 12, 76, 44,
  108, 28, 92, 60, 124, 10, 74, 26, 90, 122, 6, 70, 38, 102, 22, 86, 54, 118, 46, 110, 94, 62, 126,
  1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 45, 109,
  29, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39,
  103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  148, 142, 0, 0, 265, 246, 246, 0, 258, 0, 261, 254, 377, 0, 349, 379, 361, 0, 0, 239, 254, 252,
  0, 255, 172, 154, 0, 0, 344, 366, 273, 0, 255, 452, 456, 0, 0, 354, 377, 462, 0, 459, 375, 369,
  0, 0, 248, 255, 365, 0, 355, 270, 261, 0, 0, 372, 367, 241, 242, 0, 0, 467, 460, 345, 0, 418,
  247, 250, 0, 0, 362, 355, 563, 0, 560, 479, 470, 0, 0, 454, 459, 374, 0, 350, 173, 0, 182, 240,
  252, 0, 238, 253, 0, 0, 374, 369, 259, 269, 0, 0, 466, 465, 377, 0, 348, 274, 243, 0, 0, 355,
  354, 246, 0, 247, 353, 358, 0, 0, 159, 146, 255, 0, 257, 261, 0, 258, 146, 151, 0, 241, 0, 250,
  367, 361, 0, 0, 252, 271, 172, 0, 161, 258, 253, 0, 0, 409, 346, 283, 0, 247, 364, 354, 0, 0,
  452, 462, 383, 0, 370, 253, 260, 0, 0, 345, 367, 251, 0, 256, 241, 250, 0, 0, 153, 148, 245, 0,
  242, 359, 364, 0, 0, 284, 261, 456, 0, 453, 355, 366, 0, 0, 342, 361, 442, 0, 467, 539, 574, 0,
  0, 477, 457, 251, 0, 263, 0, 244, 247, 363, 0, 375, 457, 474, 0, 0, 351, 371, 252, 0, 259, 349,
  357, 0, 0, 456, 461, 388, 0, 368, 261, 259, 0, 0, 369, 371, 244, 0, 258, 356, 356, 0, 0, 160,
  148, 247, 0, 259, 470, 459, 0, 0, 364, 362, 244, 0, 245, 357, 345, 0, 0, 565, 574, 465, 0, 478,
  458, 484, 0, 0, 361, 370, 433, 0, 470, 574, 562, 0, 0, 581, 591, 650, 0, 646, 364, 357, 0, 0,
  444, 485, 557, 0, 579, 483, 454, 0, 0, 350, 362, 463, 0, 451, 350, 369, 0, 0, 257, 251, 458, 0,
  485, 556, 573, 0, 0, 392, 352, 445, 0, 462]

theorem paths_eq : openPaths subDepth (top 49) = paths := by decide +kernel

theorem paths_len : paths.length = 106 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 49) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 41 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 42 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 46 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 48 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 57 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 61 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 70 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 72 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 74 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 75 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 76 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 79 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 80 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 81 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 84 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 88 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 94 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 96 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 100 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 101 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 102 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 105 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 109 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 111 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 114 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 118 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 122 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 126 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 132 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 136 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 140 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 145 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 147 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 150 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 154 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 155 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 156 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 159 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 163 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 165 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 169 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 176 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 178 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 182 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 185 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 186 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 190 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 192 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 194 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 195 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 196 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 199 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 200 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 203 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 207 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 210 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 211 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 214 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 216 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 219 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 223 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 224 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 225 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 228 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 232 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 234 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 237 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 241 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 245 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 247 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 250 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 252 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 255 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 259 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 260 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 261 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 263 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 264 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 265 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 273 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 274 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 277 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 278 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 279 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 281 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 282 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 286 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 287 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 288 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 290 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 291 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 292 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 295 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 297 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 299 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 300 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 304 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 306 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 308 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 309 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 310 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 313 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 315 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 317 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 318 := forall_lt_chunk a124 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 49) :=
  covered_of_runs (top_valid 49) paths_eq (by decide) (by decide)
    (fun i hi => a125 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part049
