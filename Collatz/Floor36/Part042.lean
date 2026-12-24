import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 42 of 52 (212 runs). -/

namespace Collatz.Floor36.Part042

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 12, 76, 28, 92, 60, 34, 98, 82, 50, 114, 10,
  74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54, 14, 78, 46, 110, 30, 94, 62, 126, 1,
  65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117,
  13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 107, 59, 123, 7, 71,
  39, 103, 23, 87, 55, 119, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  384, 0, 354, 254, 249, 0, 0, 258, 244, 177, 0, 145, 266, 262, 0, 0, 377, 355, 457, 0, 461, 354,
  361, 0, 0, 259, 264, 366, 0, 341, 260, 249, 0, 0, 259, 277, 157, 0, 161, 275, 0, 241, 160, 152,
  0, 374, 356, 0, 0, 255, 243, 292, 0, 250, 248, 268, 0, 0, 147, 155, 250, 276, 0, 0, 370, 370,
  249, 0, 243, 253, 247, 0, 0, 358, 347, 166, 0, 159, 271, 243, 0, 0, 249, 265, 353, 0, 356, 362,
  348, 0, 0, 485, 452, 356, 0, 349, 481, 457, 0, 0, 365, 398, 248, 0, 258, 362, 355, 0, 0, 257,
  252, 244, 0, 269, 0, 343, 350, 475, 0, 458, 379, 366, 0, 0, 257, 252, 446, 0, 443, 596, 539, 0,
  0, 372, 351, 476, 0, 446, 357, 363, 0, 0, 465, 458, 573, 0, 546, 469, 474, 0, 0, 484, 467, 353,
  0, 363, 270, 279, 0, 0, 352, 365, 564, 0, 559, 455, 514, 0, 0, 665, 641, 559, 0, 573, 490, 455,
  0, 0, 364, 365, 457, 0, 466, 582, 567, 0, 0, 357, 364, 462, 0, 467, 358, 371, 0, 0, 252, 250,
  347, 0, 362, 244, 244, 0, 0, 257, 243, 142, 0, 145, 348, 362, 0, 0, 445, 468, 370, 0, 369, 245,
  254, 0, 0, 569, 441, 566, 0, 546, 350, 357, 0, 0, 478, 469, 251, 0, 249, 170, 156, 0, 0, 246,
  256, 352, 0, 351, 475, 449, 0, 0, 353, 349, 247, 0, 244, 355, 401, 0, 0, 249, 257, 358, 0, 360,
  0, 258, 246, 0, 266, 249, 167, 0, 159, 241, 269, 0, 0, 377, 351, 359, 0, 368, 455, 459, 0, 0,
  452, 460, 357, 0, 369, 453, 473, 0, 0, 548, 551, 249, 257, 0, 0, 359, 385, 262, 0, 238, 355, 357,
  0, 0, 470, 461, 354, 0, 373, 260, 257, 0]

theorem paths_eq : openPaths subDepth (top 42) = paths := by decide +kernel

theorem paths_len : paths.length = 106 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 42) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 21 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 27 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 50 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 74 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 86 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 88 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 91 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 92 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 93 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 120 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 124 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 126 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 128 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 129 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 130 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 133 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 135 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 137 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 138 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 142 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 143 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 144 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 146 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 147 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 148 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 151 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 152 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 153 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 156 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 160 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 162 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 164 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 165 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 166 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 169 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 170 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 171 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 173 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 174 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 178 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 180 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 182 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 183 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 184 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 187 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 189 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 191 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 192 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 196 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 198 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 201 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 206 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 210 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 214 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 215 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 216 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 219 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 223 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 224 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 225 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 227 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 228 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 232 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 233 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 236 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 241 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 243 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 246 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 247 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 250 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 252 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 255 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 259 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 261 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 265 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 269 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 273 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 277 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 279 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 282 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 283 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 286 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 287 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 288 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 291 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 292 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 295 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 296 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 298 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 302 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 305 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 307 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 310 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 311 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 312 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 315 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 318 := forall_lt_chunk a126 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 42) :=
  covered_of_runs (top_valid 42) paths_eq (by decide) (by decide)
    (fun i hi => a127 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part042
