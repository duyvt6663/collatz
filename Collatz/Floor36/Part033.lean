import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 33 of 52 (212 runs). -/

namespace Collatz.Floor36.Part033

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 100, 20, 84, 52, 116, 12, 76, 44, 108,
  28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38,
  102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 33, 97, 81, 49, 113, 5, 69, 21, 85, 53,
  13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 75, 43, 107, 27, 91, 59, 123,
  7, 71, 103, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  246, 0, 247, 0, 258, 249, 379, 0, 374, 152, 159, 0, 0, 235, 244, 0, 343, 359, 254, 0, 240, 459,
  461, 0, 0, 354, 340, 272, 0, 258, 151, 161, 0, 0, 239, 261, 357, 0, 346, 251, 254, 0, 0, 352,
  345, 261, 237, 0, 0, 266, 259, 361, 0, 360, 364, 349, 0, 0, 472, 457, 570, 0, 558, 466, 470, 0,
  0, 495, 459, 369, 0, 363, 251, 258, 0, 0, 352, 344, 393, 0, 349, 459, 463, 0, 0, 246, 303, 352,
  0, 360, 369, 352, 0, 0, 466, 468, 469, 0, 451, 351, 348, 0, 0, 481, 464, 547, 0, 579, 150, 149,
  0, 0, 249, 257, 348, 0, 353, 248, 287, 0, 0, 344, 355, 468, 0, 451, 355, 362, 0, 0, 250, 269,
  385, 0, 351, 257, 239, 0, 0, 468, 465, 352, 0, 350, 356, 358, 0, 0, 476, 473, 551, 0, 559, 449,
  477, 0, 0, 582, 531, 464, 0, 468, 474, 450, 0, 0, 345, 357, 628, 0, 551, 449, 457, 0, 0, 656,
  662, 559, 0, 584, 245, 0, 271, 147, 149, 0, 251, 0, 238, 356, 359, 0, 0, 245, 232, 0, 258, 259,
  151, 0, 150, 360, 0, 356, 252, 261, 0, 0, 244, 252, 152, 179, 0, 0, 251, 260, 358, 0, 380, 252,
  257, 0, 0, 369, 359, 453, 0, 458, 376, 371, 0, 0, 253, 246, 244, 0, 244, 354, 364, 0, 0, 370,
  365, 459, 0, 451, 470, 469, 0, 0, 369, 357, 463, 0, 483, 561, 560, 0, 244, 0, 260, 394, 360, 0,
  0, 251, 277, 372, 0, 343, 483, 453, 0, 0, 375, 377, 251, 0, 253, 269, 244, 0, 0, 364, 356, 265,
  248, 0, 238, 251, 0, 0, 143, 154, 455, 0, 454, 365, 366, 0, 0, 264, 246, 359, 0, 382, 265, 270,
  0, 0, 356, 396, 153, 0, 148, 249, 248, 0]

theorem paths_eq : openPaths subDepth (top 33) = paths := by decide +kernel

theorem paths_len : paths.length = 106 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 33) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 27 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 31 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 45 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 50 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 53 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 64 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 67 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 68 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 69 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 72 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 76 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 78 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 81 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 82 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 86 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 89 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 91 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 94 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 95 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 96 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 98 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 99 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 103 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 104 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 105 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 107 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 109 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 114 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 117 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 121 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 123 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 125 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 126 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 130 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 132 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 135 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 139 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 140 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 141 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 144 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 148 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 149 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 150 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 152 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 153 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 154 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 157 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 158 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 159 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 161 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 162 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 163 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 167 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 168 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 170 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 171 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 172 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 175 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 176 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 177 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 179 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 180 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 184 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 189 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 193 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 197 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 201 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 204 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 209 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 214 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 216 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 219 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 223 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 225 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 227 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 228 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 232 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 236 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 238 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 242 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 243 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 245 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 246 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 247 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 250 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 252 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 254 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 255 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 256 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 258 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 261 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 265 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 267 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 270 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 271 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 274 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 276 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 280 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 284 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 286 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 292 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 296 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 297 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 301 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 303 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 306 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 310 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 312 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 318 := forall_lt_chunk a125 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 33) :=
  covered_of_runs (top_valid 33) paths_eq (by decide) (by decide)
    (fun i hi => a126 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part033
