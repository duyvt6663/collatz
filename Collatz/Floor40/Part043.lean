import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 43 of 530 (188 runs). -/

namespace Collatz.Floor40.Part043

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 120, 4, 20, 84, 52, 12, 44, 108, 28, 92,
  60, 124, 18, 50, 114, 10, 74, 90, 58, 122, 78, 46, 110, 30, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  41, 105, 25, 89, 57, 121, 69, 37, 101, 13, 77, 45, 109, 29, 61, 125, 3, 67, 35, 99, 19, 83, 51,
  115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 419, 409, 307, 0, 324, 433, 404, 0, 0, 507, 478, 324, 0, 313, 404, 421, 0, 0, 322, 318, 207,
  0, 206, 396, 411, 0, 0, 305, 296, 215, 0, 221, 314, 304, 0, 0, 203, 203, 309, 0, 358, 0, 217,
  197, 216, 0, 211, 309, 303, 0, 0, 221, 215, 200, 0, 193, 0, 196, 207, 210, 204, 0, 0, 309, 307,
  414, 0, 399, 309, 352, 0, 0, 220, 215, 316, 0, 307, 0, 214, 222, 218, 199, 0, 0, 339, 314, 216,
  0, 199, 317, 309, 0, 0, 324, 308, 326, 0, 326, 408, 399, 0, 0, 201, 213, 335, 0, 321, 205, 203,
  0, 0, 201, 199, 205, 0, 218, 305, 316, 0, 0, 313, 326, 417, 0, 399, 419, 421, 0, 0, 308, 303,
  423, 0, 398, 534, 506, 0, 0, 202, 216, 237, 212, 0, 0, 308, 319, 397, 0, 417, 322, 299, 0, 0,
  205, 208, 303, 0, 309, 0, 208, 211, 331, 0, 302, 202, 212, 0, 307, 0, 330, 225, 210, 0, 0, 409,
  405, 321, 0, 310, 195, 218, 0, 212, 0, 205, 320, 298, 0, 0, 401, 409, 301, 0, 301, 426, 424, 0,
  0, 522, 519, 604, 0, 618, 524, 508, 0, 0, 426, 414, 504, 0, 515, 425, 409, 0, 0, 499, 536, 307,
  0, 316, 445, 421, 0, 0, 317, 294, 209, 0, 201, 429, 411, 0, 0, 296, 299, 322, 0, 312, 431, 436,
  0, 0, 502, 485, 427, 0, 422, 424, 405, 0, 0, 309, 303, 220, 0, 209, 300, 304, 0, 0, 311, 307,
  399, 0, 436, 311, 319, 0, 0, 208, 198, 306, 0, 295, 200, 207, 0, 0, 216, 196]

theorem paths_eq : openPaths subDepth (top 43) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 43) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 11 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 12 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 15 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 16 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 37 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 49 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 54 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 60 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 65 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 68 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 75 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 79 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 82 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 86 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 90 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 94 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 118 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 126 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 134 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 135 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 136 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 140 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 145 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 147 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 149 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 151 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 156 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 160 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 164 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 168 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 171 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 175 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 176 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 179 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 183 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 187 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 191 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 194 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 196 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 199 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 200 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 201 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 203 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 204 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 205 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 208 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 209 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 210 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 212 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 213 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 214 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 217 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 218 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 219 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 222 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 223 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 227 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 231 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 232 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 236 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 239 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 241 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 244 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 245 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 246 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 248 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 249 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 250 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 254 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 258 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 262 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 264 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 273 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 281 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 43) :=
  covered_of_runs (top_valid 43) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part043
