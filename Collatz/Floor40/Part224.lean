import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 224 of 530 (184 runs). -/

namespace Collatz.Floor40.Part224

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 88, 56, 120, 2, 66, 34, 98, 82, 50, 114, 74, 26, 90, 122, 6, 70, 38,
  102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 99,
  19, 83, 51, 115, 11, 43, 107, 7, 71, 39, 103, 23, 87, 55, 119, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 325, 299, 401, 0, 415, 318, 310, 0, 0, 208, 204, 315, 0, 303, 199, 212, 0, 0, 209, 209, 206,
  0, 208, 300, 305, 0, 0, 203, 209, 207, 213, 0, 0, 315, 305, 306, 0, 301, 413, 403, 0, 212, 0,
  215, 302, 301, 0, 0, 208, 237, 199, 204, 0, 200, 210, 0, 0, 316, 306, 222, 231, 0, 0, 322, 317,
  424, 0, 406, 497, 527, 0, 0, 411, 410, 419, 0, 418, 304, 306, 0, 0, 213, 209, 289, 0, 325, 306,
  315, 0, 0, 401, 416, 294, 0, 304, 204, 222, 0, 0, 312, 315, 202, 0, 207, 231, 214, 0, 419, 0,
  442, 309, 340, 0, 0, 205, 211, 301, 0, 302, 512, 501, 0, 0, 424, 397, 425, 0, 417, 306, 318, 0,
  0, 308, 323, 401, 0, 412, 516, 511, 0, 0, 436, 421, 531, 0, 521, 646, 588, 0, 0, 500, 488, 424,
  0, 413, 214, 199, 0, 211, 0, 208, 316, 325, 0, 0, 440, 406, 310, 0, 317, 207, 205, 0, 0, 310,
  304, 404, 0, 395, 301, 296, 0, 0, 395, 439, 510, 0, 500, 328, 301, 0, 0, 427, 408, 310, 0, 304,
  200, 224, 0, 0, 216, 206, 306, 0, 314, 0, 218, 203, 236, 0, 201, 300, 297, 0, 0, 304, 314, 397,
  0, 399, 222, 199, 0, 207, 0, 251, 332, 310, 0, 307, 0, 322, 214, 202, 0, 0, 406, 418, 310, 0,
  312, 304, 317, 0, 0, 400, 447, 502, 0, 486, 412, 449, 0, 230, 0, 206, 311, 304, 0, 0, 208, 199,
  297, 0, 315, 412, 402, 0, 0, 310, 297, 192, 0, 202]

theorem paths_eq : openPaths subDepth (top 224) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 224) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 55 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 79 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 87 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 91 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 95 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 102 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 106 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 110 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 112 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 117 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 120 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 121 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 124 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 125 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 126 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 128 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 130 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 134 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 137 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 138 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 139 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 142 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 143 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 144 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 146 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 147 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 148 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 151 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 152 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 153 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 155 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 157 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 162 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 166 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 167 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 170 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 175 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 177 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 180 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 184 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 185 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 186 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 188 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 189 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 193 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 197 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 210 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 218 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 223 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 228 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 231 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 234 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 239 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 242 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 244 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 248 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 249 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 251 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 252 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 259 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 264 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 267 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 268 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 272 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 224) :=
  covered_of_runs (top_valid 224) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part224
