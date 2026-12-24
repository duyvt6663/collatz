import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 19 of 52 (212 runs). -/

namespace Collatz.Floor36.Part019

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 88, 56, 120, 4, 68, 20, 84, 116, 12, 76, 44, 108,
  28, 92, 60, 124, 66, 34, 98, 18, 82, 10, 74, 42, 106, 26, 90, 58, 122, 46, 110, 94, 62, 126, 1,
  65, 33, 97, 17, 81, 113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13,
  45, 109, 29, 93, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39,
  103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  599, 556, 0, 0, 463, 442, 472, 0, 467, 351, 380, 0, 0, 256, 251, 355, 0, 344, 345, 355, 0, 0,
  491, 445, 246, 0, 244, 378, 352, 0, 0, 390, 347, 459, 0, 464, 0, 251, 267, 354, 0, 364, 265, 262,
  0, 0, 149, 152, 256, 0, 252, 242, 0, 252, 380, 371, 0, 244, 0, 252, 254, 273, 0, 0, 151, 146,
  261, 0, 264, 371, 374, 0, 0, 452, 446, 346, 0, 345, 255, 256, 0, 0, 370, 374, 249, 257, 0, 0,
  360, 362, 259, 0, 244, 267, 264, 0, 0, 152, 165, 0, 266, 261, 356, 0, 375, 351, 361, 0, 0, 476,
  442, 148, 0, 150, 274, 271, 0, 0, 362, 352, 258, 0, 255, 0, 246, 254, 158, 0, 146, 0, 245, 245,
  372, 0, 358, 238, 240, 0, 0, 479, 465, 372, 0, 370, 245, 243, 0, 0, 372, 360, 246, 0, 259, 354,
  368, 0, 264, 0, 247, 458, 444, 0, 0, 372, 358, 265, 0, 264, 383, 373, 0, 0, 557, 537, 475, 0,
  468, 465, 442, 0, 0, 357, 365, 341, 0, 380, 238, 246, 0, 0, 253, 251, 153, 0, 152, 358, 364, 0,
  0, 262, 271, 441, 0, 474, 373, 391, 0, 0, 244, 249, 238, 244, 0, 0, 360, 373, 148, 0, 179, 264,
  241, 0, 481, 449, 0, 0, 557, 567, 371, 0, 351, 486, 456, 0, 0, 353, 357, 252, 0, 259, 479, 462,
  0, 0, 357, 362, 566, 0, 570, 697, 640, 0, 0, 537, 543, 458, 0, 470, 551, 581, 0, 0, 464, 464,
  474, 0, 462, 359, 354, 0, 0, 259, 242, 356, 0, 338, 354, 353, 0, 0, 446, 453, 180, 0, 147, 246,
  239, 0, 0, 357, 367, 262, 0, 237, 244, 248, 0, 0, 363, 363, 367, 0, 357, 460, 447, 0, 0, 459,
  448, 352, 0, 357, 447, 482, 0, 0, 566, 555]

theorem paths_eq : openPaths subDepth (top 19) = paths := by decide +kernel

theorem paths_len : paths.length = 106 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 19) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 9 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 13 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 15 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 18 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 23 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 26 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 28 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 32 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 33 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 35 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 38 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 41 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 43 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 48 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 53 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 55 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 59 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 64 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 68 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 70 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 73 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 74 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 77 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 79 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 83 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 85 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 89 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 92 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 97 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 104 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 106 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 109 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 110 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 114 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 118 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 120 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 125 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 130 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 132 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 135 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 139 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 140 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 141 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 144 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 148 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 150 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 153 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 156 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 159 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 160 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 163 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 165 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 168 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 172 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 173 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 174 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 176 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 177 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 178 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 182 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 185 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 187 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 192 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 196 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 200 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 203 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 204 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 208 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 211 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 215 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 219 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 222 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 223 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 226 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 228 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 231 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 232 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 235 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 237 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 240 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 241 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 244 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 246 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 248 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 249 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 250 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 253 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 254 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 255 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 257 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 258 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 259 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 262 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 263 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 264 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 266 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 267 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 271 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 273 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 276 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 280 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 281 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 285 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 289 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 291 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 295 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 299 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 302 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 303 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 304 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 307 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 308 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 311 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 312 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 313 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 316 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 317 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 318 := forall_lt_chunk a125 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 19) :=
  covered_of_runs (top_valid 19) paths_eq (by decide) (by decide)
    (fun i hi => a126 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part019
