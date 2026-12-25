import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 29 of 530 (188 runs). -/

namespace Collatz.Floor40.Part029

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 74, 42, 106, 26, 90, 58, 122, 6,
  38, 102, 14, 78, 46, 110, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89,
  57, 69, 21, 85, 117, 77, 45, 109, 29, 93, 61, 125, 83, 51, 115, 11, 75, 27, 59, 123, 15, 47, 111,
  95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 206, 219, 214, 210, 0, 0, 312, 305, 414, 0, 402, 309, 324, 0, 0, 213, 222, 300, 0, 303, 414,
  406, 0, 0, 292, 306, 406, 0, 413, 517, 498, 0, 0, 309, 315, 439, 0, 423, 301, 309, 0, 0, 198,
  200, 310, 0, 304, 431, 414, 0, 0, 521, 509, 407, 0, 451, 516, 491, 0, 0, 598, 588, 508, 0, 533,
  425, 422, 0, 0, 502, 539, 393, 0, 420, 408, 394, 0, 0, 324, 365, 205, 0, 205, 297, 303, 0, 0,
  305, 331, 407, 0, 418, 318, 329, 0, 0, 199, 219, 418, 0, 404, 305, 359, 0, 0, 303, 311, 439, 0,
  407, 501, 522, 0, 0, 396, 410, 241, 201, 0, 0, 314, 313, 201, 0, 216, 303, 303, 0, 0, 424, 407,
  308, 0, 313, 202, 197, 0, 0, 216, 203, 211, 201, 0, 0, 297, 294, 225, 234, 0, 0, 289, 300, 298,
  0, 300, 419, 394, 0, 219, 0, 212, 301, 328, 0, 0, 209, 215, 327, 0, 321, 418, 401, 0, 0, 503,
  503, 419, 0, 443, 422, 409, 0, 0, 294, 334, 221, 0, 233, 317, 321, 0, 0, 295, 296, 400, 0, 429,
  308, 311, 0, 0, 217, 208, 318, 0, 310, 217, 204, 0, 0, 208, 227, 0, 211, 196, 0, 215, 213, 336,
  0, 306, 0, 199, 206, 208, 208, 0, 0, 313, 320, 219, 0, 219, 321, 339, 0, 0, 421, 398, 318, 0,
  308, 219, 230, 0, 213, 251, 0, 0, 310, 306, 206, 0, 207, 300, 309, 0, 0, 224, 202, 0, 304, 298,
  431, 424, 0, 0, 290, 316, 0, 219, 220, 212, 223, 0, 0, 306, 310, 226, 215, 0]

theorem paths_eq : openPaths subDepth (top 29) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 29) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 31 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 34 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 36 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 48 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 49 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 53 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 54 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 56 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 57 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 58 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 61 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 62 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 63 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 65 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 66 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 67 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 70 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 71 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 72 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 74 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 75 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 76 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 80 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 84 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 88 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 90 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 94 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 99 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 101 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 103 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 107 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 110 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 111 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 112 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 115 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 116 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 118 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 122 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 126 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 130 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 131 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 134 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 139 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 142 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 147 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 152 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 155 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 157 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 161 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 163 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 168 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 171 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 172 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 176 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 177 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 179 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 180 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 181 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 185 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 189 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 193 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 195 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 197 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 199 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 204 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 207 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 212 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 217 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 221 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 225 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 230 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 234 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 238 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 239 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 246 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 255 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 263 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 265 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 273 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 29) :=
  covered_of_runs (top_valid 29) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part029
