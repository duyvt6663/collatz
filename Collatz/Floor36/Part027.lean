import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 27 of 52 (212 runs). -/

namespace Collatz.Floor36.Part027

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 16, 80, 112, 36, 100, 84, 52, 116, 12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18,
  82, 50, 114, 10, 74, 106, 26, 90, 58, 122, 6, 38, 102, 22, 86, 14, 78, 46, 110, 30, 94, 62, 126,
  1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117,
  13, 77, 45, 109, 29, 93, 61, 125, 3, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123,
  7, 71, 39, 103, 23, 87, 55, 119, 47, 111, 31, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 151, 173, 257, 0, 240, 257, 0, 261, 372, 366, 0, 239, 0, 247, 0, 243, 262, 154, 0, 160, 0,
  257, 241, 354, 0, 350, 258, 257, 0, 0, 240, 268, 374, 0, 364, 145, 160, 0, 0, 242, 259, 251, 0,
  248, 368, 359, 0, 0, 364, 384, 450, 0, 449, 455, 466, 0, 0, 365, 345, 247, 0, 274, 361, 357, 0,
  0, 566, 556, 482, 0, 472, 466, 471, 0, 0, 362, 351, 241, 0, 239, 356, 351, 0, 246, 0, 252, 245,
  253, 0, 0, 376, 366, 351, 0, 364, 486, 447, 0, 0, 236, 297, 244, 259, 0, 0, 374, 347, 173, 0,
  163, 248, 241, 0, 354, 347, 0, 0, 248, 258, 447, 0, 449, 351, 363, 0, 0, 271, 268, 151, 0, 152,
  251, 237, 0, 0, 349, 366, 458, 0, 447, 354, 353, 0, 0, 250, 239, 350, 0, 362, 551, 561, 0, 0,
  451, 462, 464, 0, 469, 354, 356, 0, 0, 264, 241, 369, 0, 347, 168, 156, 0, 0, 280, 265, 244, 0,
  247, 376, 363, 0, 0, 378, 340, 447, 0, 464, 360, 356, 0, 0, 449, 453, 383, 0, 358, 264, 275, 0,
  0, 451, 455, 571, 0, 578, 353, 354, 0, 0, 445, 456, 362, 0, 373, 463, 478, 0, 0, 547, 553, 460,
  0, 493, 572, 564, 0, 0, 634, 643, 571, 0, 550, 453, 450, 0, 0, 258, 258, 242, 267, 0, 0, 366,
  361, 450, 0, 461, 352, 363, 0, 0, 264, 235, 380, 0, 389, 394, 355, 0, 0, 489, 451, 560, 0, 576,
  446, 458, 0, 0, 463, 457, 356, 0, 354, 246, 259, 0, 0, 361, 357, 360, 0, 351, 446, 471, 0, 0,
  346, 367, 257, 0, 234, 387, 348, 0, 0, 249, 247, 254, 0, 259, 182, 154, 0, 151, 154, 0, 0, 261,
  247, 250, 0, 245, 0, 269, 241, 377, 0, 362]

theorem paths_eq : openPaths subDepth (top 27) = paths := by decide +kernel

theorem paths_len : paths.length = 106 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 27) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 60 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 63 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 69 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 72 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 73 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 76 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 78 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 81 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 84 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 88 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 92 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 95 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 96 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 97 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 106 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 108 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 112 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 115 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 119 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 122 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 124 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 128 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 132 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 136 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 138 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 140 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 141 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 145 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 147 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 150 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 151 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 154 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 155 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 156 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 158 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 159 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 163 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 165 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 168 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 173 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 177 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 181 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 183 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 185 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 186 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 190 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 191 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 192 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 195 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 199 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 200 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 201 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 203 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 204 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 210 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 213 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 214 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 217 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 218 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 219 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 221 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 222 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 223 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 226 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 227 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 228 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 230 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 231 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 232 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 236 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 241 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 243 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 245 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 246 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 250 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 252 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 255 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 259 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 260 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 261 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 263 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 264 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 265 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 268 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 269 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 270 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 273 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 277 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 279 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 282 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 283 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 286 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 288 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 291 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 295 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 299 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 304 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 309 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 314 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 317 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 318 := forall_lt_chunk a124 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 27) :=
  covered_of_runs (top_valid 27) paths_eq (by decide) (by decide)
    (fun i hi => a125 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part027
