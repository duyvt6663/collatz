import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 321 of 530 (188 runs). -/

namespace Collatz.Floor40.Part321

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 28, 92, 60, 124, 18, 82, 50, 10, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 113, 9, 73, 41, 105, 25, 89, 121, 5, 69, 101,
  21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 11, 27, 91, 59, 71, 39, 103, 55, 119, 31, 95,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  597, 0, 589, 520, 546, 0, 0, 425, 394, 541, 0, 501, 391, 415, 0, 0, 547, 505, 315, 0, 290, 403,
  409, 0, 0, 306, 330, 202, 0, 197, 426, 400, 0, 0, 308, 317, 311, 0, 288, 446, 410, 0, 0, 507,
  495, 411, 0, 430, 416, 400, 0, 0, 312, 328, 206, 0, 224, 322, 306, 0, 0, 507, 547, 415, 0, 396,
  424, 402, 0, 0, 324, 306, 299, 0, 317, 215, 213, 0, 0, 205, 215, 312, 324, 0, 0, 215, 205, 405,
  0, 413, 311, 349, 0, 305, 0, 309, 238, 226, 0, 0, 206, 200, 200, 225, 0, 202, 0, 218, 303, 305,
  0, 0, 403, 398, 327, 0, 321, 200, 205, 0, 0, 305, 315, 454, 0, 437, 305, 299, 0, 0, 224, 211,
  306, 0, 302, 211, 207, 0, 0, 310, 314, 217, 206, 0, 0, 303, 303, 415, 0, 414, 289, 314, 0, 0,
  199, 216, 425, 0, 413, 505, 544, 0, 0, 320, 305, 428, 0, 431, 323, 314, 0, 0, 212, 211, 202, 0,
  215, 0, 202, 209, 410, 0, 428, 325, 313, 0, 0, 199, 201, 324, 0, 315, 216, 206, 0, 0, 340, 311,
  220, 205, 0, 0, 212, 207, 339, 0, 314, 0, 205, 208, 213, 0, 236, 318, 299, 0, 0, 310, 301, 421,
  0, 433, 419, 412, 0, 0, 520, 507, 292, 0, 334, 405, 412, 0, 0, 300, 299, 204, 0, 201, 397, 404,
  0, 0, 306, 322, 0, 211, 204, 307, 0, 296, 203, 203, 0, 0, 231, 199, 0, 323, 306, 315, 0, 299,
  414, 417, 0, 306, 314, 0, 0, 211, 211, 211, 218, 0, 0, 304, 311, 205, 199, 0]

theorem paths_eq : openPaths subDepth (top 321) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 321) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 4 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 9 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 11 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 12 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 13 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 16 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 17 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 18 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 21 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 22 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 26 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 30 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 31 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 35 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 38 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 40 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 43 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 44 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 45 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 47 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 48 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 49 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 53 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 57 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 61 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 62 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 63 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 65 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 66 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 67 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 71 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 74 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 79 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 82 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 87 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 89 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 91 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 95 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 100 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 103 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 108 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 112 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 113 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 116 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 121 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 123 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 125 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 127 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 132 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 135 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 140 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 145 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 147 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 149 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 151 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 156 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 158 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 159 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 160 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 165 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 174 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 182 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 184 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 189 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 197 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 202 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 206 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 210 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 214 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 218 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 221 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 222 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 223 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 226 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 227 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 230 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 232 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 236 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 240 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 241 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 245 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 249 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 252 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 257 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 260 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 263 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 265 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 273 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 278 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 321) :=
  covered_of_runs (top_valid 321) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part321
