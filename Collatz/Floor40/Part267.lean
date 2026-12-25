import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 267 of 530 (188 runs). -/

namespace Collatz.Floor40.Part267

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 26, 90, 58, 122, 6, 70,
  102, 14, 78, 46, 110, 30, 94, 62, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 57, 121,
  37, 85, 53, 117, 13, 77, 45, 29, 93, 61, 125, 19, 83, 51, 43, 107, 27, 91, 123, 15, 79, 111, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  221, 0, 211, 307, 309, 0, 193, 0, 213, 221, 194, 0, 0, 305, 320, 304, 0, 297, 420, 406, 0, 0,
  400, 448, 501, 0, 493, 298, 305, 0, 0, 448, 442, 301, 0, 328, 208, 204, 0, 0, 417, 399, 305, 0,
  305, 516, 497, 0, 0, 434, 404, 412, 0, 421, 302, 316, 0, 0, 513, 506, 405, 0, 406, 605, 593, 0,
  0, 519, 500, 431, 0, 410, 320, 306, 0, 0, 408, 423, 512, 0, 537, 305, 322, 0, 0, 412, 425, 300,
  0, 321, 203, 210, 0, 0, 400, 428, 301, 0, 322, 201, 202, 0, 0, 307, 333, 507, 0, 488, 429, 409,
  0, 0, 418, 406, 312, 0, 306, 321, 335, 0, 0, 225, 204, 210, 0, 200, 0, 293, 335, 209, 0, 218,
  438, 405, 0, 0, 287, 300, 202, 0, 205, 304, 356, 0, 209, 0, 206, 0, 303, 314, 425, 0, 401, 296,
  326, 0, 0, 226, 201, 306, 0, 306, 208, 209, 0, 0, 231, 213, 501, 521, 0, 0, 404, 430, 418, 0,
  449, 301, 302, 0, 0, 204, 193, 297, 0, 319, 306, 309, 0, 0, 416, 392, 324, 0, 328, 198, 207, 0,
  0, 401, 418, 318, 0, 296, 217, 204, 0, 199, 0, 199, 307, 300, 0, 217, 219, 0, 205, 216, 0, 0,
  311, 301, 221, 0, 226, 318, 350, 0, 0, 204, 207, 202, 0, 217, 0, 305, 301, 204, 0, 203, 426, 415,
  0, 0, 316, 331, 311, 321, 0, 0, 223, 195, 215, 0, 221, 212, 209, 0, 0, 302, 308, 405, 0, 450,
  301, 313, 0, 302, 0, 318, 210, 0, 212, 324, 300, 0, 222, 0, 236, 208, 0, 206]

theorem paths_eq : openPaths subDepth (top 267) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 267) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 24 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 26 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 28 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 32 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 35 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 40 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 44 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 49 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 50 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 51 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 53 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 55 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 58 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 59 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 60 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 62 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 63 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 64 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 67 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 68 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 69 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 71 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 73 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 77 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 78 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 80 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 81 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 85 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 86 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 89 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 94 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 95 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 98 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 103 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 105 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 107 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 108 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 109 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 112 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 113 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 116 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 118 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 123 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 128 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 132 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 133 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 137 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 141 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 144 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 149 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 152 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 154 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 159 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 162 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 174 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 176 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 178 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 183 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 186 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 190 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 191 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 194 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 199 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 200 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 203 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 207 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 211 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 216 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 221 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 225 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 229 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 236 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 240 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 241 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 245 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 252 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 256 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 260 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 263 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 265 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 269 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 273 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 281 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 267) :=
  covered_of_runs (top_valid 267) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part267
