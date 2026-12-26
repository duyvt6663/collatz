import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 340 of 530 (188 runs). -/

namespace Collatz.Floor40.Part340

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 48, 112, 8, 72, 88, 56, 120, 76, 44, 108, 28, 2, 18, 82, 50, 10, 42, 106, 26, 90, 58, 122, 6,
  70, 38, 102, 22, 86, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 67,
  35, 99, 11, 75, 43, 107, 27, 59, 123, 7, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  201, 0, 214, 0, 205, 205, 296, 0, 340, 213, 219, 0, 0, 309, 292, 309, 0, 295, 296, 307, 0, 0,
  419, 404, 211, 0, 220, 320, 317, 0, 0, 192, 221, 225, 0, 219, 207, 199, 0, 0, 311, 304, 232, 0,
  221, 222, 205, 0, 208, 0, 223, 0, 197, 220, 312, 0, 346, 448, 408, 0, 0, 319, 329, 230, 0, 207,
  294, 311, 0, 0, 430, 408, 313, 0, 306, 238, 201, 0, 0, 335, 303, 217, 0, 215, 298, 313, 0, 210,
  0, 196, 322, 313, 0, 0, 423, 400, 323, 0, 307, 219, 201, 0, 0, 426, 443, 527, 0, 495, 284, 300,
  0, 0, 432, 438, 396, 0, 389, 309, 306, 0, 0, 420, 447, 503, 0, 506, 589, 660, 0, 0, 504, 514,
  409, 0, 406, 535, 511, 0, 0, 397, 410, 513, 0, 507, 325, 307, 0, 0, 402, 424, 302, 0, 302, 211,
  195, 0, 0, 420, 400, 340, 0, 296, 310, 306, 0, 0, 393, 424, 504, 0, 512, 399, 411, 0, 0, 416,
  399, 299, 0, 317, 205, 206, 0, 0, 300, 312, 304, 0, 309, 417, 429, 0, 0, 308, 299, 205, 0, 210,
  297, 311, 0, 0, 212, 207, 211, 0, 214, 223, 0, 202, 318, 299, 0, 0, 199, 205, 298, 305, 0, 0,
  211, 201, 417, 0, 438, 325, 313, 0, 0, 215, 221, 199, 210, 0, 0, 309, 296, 220, 0, 198, 0, 205,
  218, 319, 0, 326, 418, 451, 0, 0, 321, 324, 213, 0, 198, 325, 314, 0, 0, 426, 410, 320, 0, 297,
  403, 417, 0, 0, 511, 503, 326, 0, 306, 413, 421, 0, 0, 304, 291, 208, 0, 199]

theorem paths_eq : openPaths subDepth (top 340) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 340) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 58 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 71 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 74 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 79 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 81 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 85 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 90 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 94 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 95 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 98 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 103 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 121 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 123 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 125 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 126 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 127 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 130 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 131 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 132 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 134 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 135 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 136 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 139 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 140 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 141 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 143 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 144 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 148 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 149 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 152 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 157 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 158 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 161 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 163 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 167 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 168 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 170 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 171 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 172 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 175 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 176 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 184 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 186 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 189 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 190 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 198 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 210 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 217 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 222 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 224 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 226 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 231 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 236 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 241 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 245 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 247 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 251 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 255 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 259 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 260 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 263 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 265 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 268 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 269 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 270 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 273 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 340) :=
  covered_of_runs (top_valid 340) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part340
