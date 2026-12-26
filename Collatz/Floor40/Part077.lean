import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 77 of 530 (188 runs). -/

namespace Collatz.Floor40.Part077

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 48, 112, 24, 88, 56, 68, 20, 84, 116, 2, 66, 34, 98, 18, 82, 50, 42, 90, 58, 122, 6,
  70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 107, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  307, 300, 0, 409, 0, 431, 312, 316, 0, 217, 210, 0, 0, 314, 312, 328, 321, 0, 0, 198, 207, 216,
  0, 211, 204, 0, 223, 211, 0, 207, 300, 295, 0, 210, 0, 210, 311, 0, 312, 419, 409, 0, 0, 318,
  313, 222, 0, 209, 303, 313, 0, 0, 204, 206, 235, 0, 209, 218, 208, 0, 206, 223, 0, 0, 305, 303,
  220, 0, 221, 498, 528, 0, 0, 412, 394, 418, 0, 407, 301, 316, 0, 0, 212, 203, 308, 0, 301, 310,
  325, 0, 0, 424, 421, 302, 0, 312, 226, 221, 0, 0, 401, 399, 312, 0, 304, 236, 210, 0, 199, 0,
  206, 318, 315, 0, 0, 201, 205, 317, 0, 339, 307, 334, 0, 0, 397, 411, 421, 0, 413, 317, 313, 0,
  0, 427, 407, 510, 0, 520, 500, 500, 0, 0, 422, 417, 404, 0, 415, 308, 321, 0, 0, 510, 564, 414,
  0, 408, 606, 605, 0, 0, 518, 508, 218, 0, 209, 320, 342, 0, 214, 0, 214, 217, 220, 0, 0, 305,
  299, 306, 0, 301, 410, 411, 0, 0, 425, 411, 499, 0, 507, 350, 308, 0, 0, 433, 402, 306, 0, 303,
  208, 205, 0, 0, 427, 395, 305, 0, 301, 0, 223, 216, 325, 0, 317, 201, 222, 0, 0, 296, 295, 406,
  0, 405, 304, 315, 0, 0, 229, 208, 215, 0, 211, 319, 299, 0, 197, 0, 245, 0, 431, 416, 334, 0,
  296, 222, 205, 0, 0, 348, 301, 508, 0, 486, 418, 412, 0, 0, 415, 428, 312, 0, 310, 300, 321, 0,
  0, 211, 220, 218, 0, 222, 0, 331, 307, 212, 0, 210, 390, 396, 0, 0, 309, 296]

theorem paths_eq : openPaths subDepth (top 77) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 77) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 74 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 75 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 77 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 91 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 117 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 126 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 128 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 130 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 134 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 135 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 138 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 139 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 142 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 143 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 144 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 146 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 148 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 151 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 152 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 153 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 155 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 156 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 157 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 160 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 161 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 164 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 166 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 171 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 176 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 179 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 181 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 184 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 185 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 186 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 188 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 189 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 193 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 194 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 197 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 202 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 210 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 213 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 218 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 223 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 228 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 232 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 238 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 239 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 247 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 249 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 251 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 252 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 253 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 256 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 272 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 280 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 77) :=
  covered_of_runs (top_valid 77) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part077
