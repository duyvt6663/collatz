import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 247 of 530 (188 runs). -/

namespace Collatz.Floor40.Part247

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 8, 72, 40, 104, 24, 88, 56, 120, 68, 36, 100, 20, 84, 52, 116, 12, 76,
  108, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 33, 97, 49, 113, 25, 89, 57, 69, 21, 85, 117, 3, 67,
  35, 99, 19, 83, 51, 43, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  343, 299, 0, 0, 424, 406, 327, 0, 309, 209, 216, 0, 0, 293, 304, 198, 0, 231, 211, 209, 0, 430,
  0, 436, 312, 297, 0, 0, 206, 201, 336, 0, 308, 480, 522, 0, 0, 396, 451, 396, 0, 422, 313, 318,
  0, 198, 0, 211, 328, 340, 0, 0, 204, 204, 321, 0, 299, 407, 416, 0, 0, 305, 344, 206, 0, 212,
  212, 228, 0, 0, 337, 297, 212, 199, 0, 219, 0, 222, 304, 308, 0, 0, 311, 310, 415, 0, 420, 398,
  428, 0, 0, 310, 330, 407, 0, 428, 502, 513, 0, 0, 519, 510, 428, 0, 401, 412, 407, 0, 0, 296,
  309, 505, 0, 510, 425, 406, 0, 0, 599, 617, 519, 0, 528, 218, 222, 0, 0, 314, 319, 220, 210, 0,
  0, 206, 203, 296, 0, 302, 293, 307, 0, 0, 453, 404, 446, 0, 439, 533, 549, 0, 0, 314, 333, 413,
  0, 410, 314, 322, 0, 0, 201, 225, 415, 0, 384, 304, 306, 0, 0, 296, 304, 399, 431, 0, 0, 320,
  314, 0, 218, 204, 302, 0, 306, 0, 322, 300, 216, 0, 204, 209, 212, 0, 217, 222, 0, 212, 218, 0,
  0, 291, 295, 220, 205, 0, 327, 316, 0, 0, 433, 410, 302, 0, 311, 198, 199, 0, 0, 311, 316, 205,
  0, 210, 209, 213, 0, 0, 197, 201, 0, 236, 217, 317, 0, 323, 218, 215, 0, 0, 493, 492, 409, 0,
  429, 427, 473, 0, 0, 317, 312, 199, 0, 203, 311, 315, 0, 0, 309, 320, 423, 0, 421, 324, 335, 0,
  0, 211, 202, 406, 0, 424, 338, 305, 0, 0, 217, 225, 206, 210, 0, 0, 314, 327]

theorem paths_eq : openPaths subDepth (top 247) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 247) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 37 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 38 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 48 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 88 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 95 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 96 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 97 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 100 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 101 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 102 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 104 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 105 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 106 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 110 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 111 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 113 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 114 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 115 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 118 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 119 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 120 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 122 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 124 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 128 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 133 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 137 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 139 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 143 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 144 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 146 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 147 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 148 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 151 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 153 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 155 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 157 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 165 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 169 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 171 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 176 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 184 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 186 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 190 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 195 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 200 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 204 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 208 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 209 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 212 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 217 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 219 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 223 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 229 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 233 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 238 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 239 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 240 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 243 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 244 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 248 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 252 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 256 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 258 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 260 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 262 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 267 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 269 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 281 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 247) :=
  covered_of_runs (top_valid 247) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part247
