import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 122 of 530 (184 runs). -/

namespace Collatz.Floor40.Part122

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 68, 20, 84, 116, 76, 44, 108, 28, 92,
  60, 124, 82, 50, 114, 10, 74, 42, 26, 90, 58, 122, 1, 65, 33, 97, 17, 81, 49, 113, 73, 41, 105,
  25, 89, 57, 121, 5, 37, 101, 13, 77, 45, 109, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11,
  75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 306, 316, 409, 0, 420, 496, 506, 0, 0, 395, 410, 422, 0, 394, 324, 302, 0, 0, 201, 217, 316,
  0, 314, 298, 318, 0, 0, 402, 406, 328, 0, 312, 201, 195, 0, 0, 312, 298, 212, 0, 205, 200, 207,
  0, 214, 208, 0, 221, 211, 0, 0, 315, 311, 205, 202, 0, 207, 0, 199, 301, 313, 0, 0, 198, 206,
  307, 0, 301, 418, 395, 0, 0, 304, 326, 196, 0, 207, 209, 0, 198, 332, 302, 0, 0, 210, 205, 315,
  0, 311, 231, 211, 0, 0, 207, 202, 312, 301, 0, 0, 207, 216, 431, 0, 424, 298, 303, 0, 294, 0,
  312, 216, 213, 0, 0, 401, 416, 355, 0, 302, 303, 309, 0, 0, 413, 393, 511, 0, 499, 399, 412, 0,
  217, 0, 205, 291, 343, 0, 0, 200, 227, 310, 0, 321, 411, 419, 0, 0, 311, 292, 217, 0, 210, 196,
  219, 0, 202, 0, 195, 319, 321, 0, 232, 0, 205, 305, 302, 0, 0, 323, 303, 435, 0, 406, 0, 200,
  222, 328, 0, 315, 223, 202, 0, 0, 344, 306, 422, 0, 402, 496, 525, 0, 0, 422, 402, 508, 0, 518,
  611, 652, 0, 0, 502, 506, 410, 0, 418, 496, 498, 0, 0, 422, 414, 407, 0, 403, 328, 328, 0, 0,
  205, 216, 301, 0, 308, 315, 311, 0, 0, 405, 392, 415, 0, 412, 300, 305, 0, 0, 415, 413, 497, 0,
  532, 314, 308, 0, 0, 406, 425, 323, 0, 315, 212, 211, 0, 0, 430, 406, 309, 0, 306, 203, 207, 0,
  0, 312, 310, 217, 0, 221, 299, 300, 0, 217, 0, 218]

theorem paths_eq : openPaths subDepth (top 122) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 122) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 6 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 10 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 12 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 14 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 16 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 21 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 24 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 32 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 37 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 39 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 43 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 48 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 69 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 70 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 90 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 125 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 126 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 128 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 129 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 130 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 134 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 136 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 144 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 145 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 149 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 153 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 158 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 160 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 165 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 169 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 171 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 173 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 176 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 179 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 184 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 186 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 188 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 189 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 190 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 193 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 194 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 195 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 197 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 198 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 199 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 202 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 203 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 204 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 206 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 207 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 208 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 211 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 212 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 213 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 215 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 217 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 222 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 225 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 229 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 231 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 235 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 239 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 240 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 242 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 243 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 247 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 248 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 251 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 256 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 257 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 265 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 267 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 271 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 122) :=
  covered_of_runs (top_valid 122) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part122
