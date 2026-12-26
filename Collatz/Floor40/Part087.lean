import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 87 of 530 (188 runs). -/

namespace Collatz.Floor40.Part087

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6,
  38, 102, 22, 86, 54, 118, 14, 78, 46, 1, 65, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 117, 109, 29, 61, 125, 67, 35, 99, 51, 115, 27, 91, 123, 7, 23, 87,
  55]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  407, 421, 0, 0, 318, 317, 199, 0, 215, 289, 323, 0, 0, 501, 498, 423, 0, 399, 412, 414, 0, 0,
  300, 299, 308, 0, 302, 199, 207, 0, 0, 195, 217, 319, 306, 0, 0, 213, 208, 405, 0, 408, 306, 291,
  0, 0, 320, 313, 204, 0, 209, 426, 447, 0, 0, 309, 292, 307, 0, 302, 402, 416, 0, 0, 520, 509,
  434, 0, 410, 398, 425, 0, 0, 498, 532, 340, 0, 312, 408, 407, 0, 0, 400, 424, 523, 0, 507, 503,
  501, 0, 0, 590, 603, 419, 0, 424, 298, 315, 0, 0, 205, 219, 300, 0, 307, 212, 207, 0, 0, 300,
  288, 217, 214, 0, 0, 304, 304, 442, 0, 395, 304, 299, 0, 0, 210, 204, 418, 0, 397, 524, 498, 0,
  0, 318, 302, 442, 0, 423, 208, 220, 0, 205, 0, 220, 295, 320, 0, 0, 415, 404, 309, 0, 327, 219,
  209, 0, 0, 330, 326, 306, 0, 313, 226, 211, 0, 0, 201, 217, 0, 203, 233, 306, 0, 301, 0, 212,
  206, 212, 0, 205, 311, 304, 0, 0, 292, 336, 406, 0, 430, 424, 402, 0, 0, 499, 498, 319, 0, 303,
  409, 425, 0, 0, 322, 305, 209, 0, 219, 412, 406, 0, 0, 310, 336, 428, 0, 399, 304, 312, 0, 0,
  203, 202, 302, 0, 313, 215, 210, 0, 0, 302, 305, 207, 200, 0, 0, 226, 203, 218, 0, 225, 0, 210,
  212, 299, 0, 302, 0, 306, 312, 327, 0, 302, 401, 400, 0, 293, 328, 0, 0, 198, 203, 204, 208, 0,
  0, 297, 335, 208, 210, 0, 0, 194, 201, 317, 0, 320, 210, 210, 0, 0, 207, 209]

theorem paths_eq : openPaths subDepth (top 87) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 87) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 19 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 31 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 34 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 61 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 64 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 65 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 66 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 68 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 69 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 70 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 73 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 74 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 75 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 78 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 79 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 82 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 83 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 84 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 86 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 87 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 88 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 91 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 93 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 95 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 97 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 102 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 105 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 110 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 115 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 117 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 119 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 121 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 126 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 128 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 129 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 130 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 133 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 135 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 137 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 139 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 144 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 148 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 149 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 152 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 157 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 159 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 162 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 167 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 171 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 179 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 181 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 185 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 188 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 189 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 190 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 193 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 194 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 195 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 198 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 199 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 203 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 207 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 208 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 212 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 215 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 217 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 222 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 225 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 230 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 235 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 239 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 243 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 247 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 249 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 252 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 253 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 256 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 261 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 266 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 271 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 275 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 280 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 87) :=
  covered_of_runs (top_valid 87) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part087
