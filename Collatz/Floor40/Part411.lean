import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 411 of 530 (184 runs). -/

namespace Collatz.Floor40.Part411

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 28, 92, 60,
  124, 2, 66, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 21, 85, 53, 13, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99,
  19, 83, 51, 115, 11, 75, 43, 107, 27, 59, 123, 39, 87, 55, 119, 15, 79, 47, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  202, 0, 216, 319, 330, 0, 0, 222, 215, 301, 0, 335, 426, 412, 0, 0, 325, 332, 204, 0, 208, 205,
  244, 0, 0, 307, 322, 245, 196, 0, 424, 0, 423, 297, 318, 0, 0, 216, 195, 311, 0, 309, 512, 515,
  0, 0, 429, 409, 412, 0, 427, 302, 301, 0, 0, 294, 314, 211, 0, 198, 214, 207, 0, 299, 0, 304,
  201, 205, 0, 0, 399, 410, 300, 0, 318, 219, 208, 0, 0, 299, 301, 214, 199, 0, 0, 199, 210, 303,
  0, 308, 294, 305, 0, 0, 440, 405, 443, 0, 411, 519, 517, 0, 0, 307, 309, 412, 0, 407, 299, 325,
  0, 0, 213, 203, 448, 0, 454, 316, 356, 0, 0, 504, 511, 423, 0, 401, 417, 411, 0, 0, 321, 329,
  486, 0, 521, 400, 428, 0, 0, 614, 600, 521, 0, 494, 432, 409, 0, 0, 307, 318, 417, 0, 406, 523,
  502, 0, 0, 310, 296, 408, 0, 419, 310, 308, 0, 0, 207, 212, 0, 310, 321, 203, 0, 207, 221, 212,
  0, 204, 0, 216, 0, 210, 229, 311, 0, 312, 392, 419, 0, 0, 325, 305, 202, 0, 237, 295, 315, 0, 0,
  507, 501, 423, 0, 402, 409, 409, 0, 0, 317, 312, 209, 0, 198, 337, 322, 0, 0, 302, 309, 436, 0,
  404, 309, 330, 0, 0, 202, 202, 424, 0, 423, 314, 312, 0, 0, 204, 208, 208, 204, 0, 0, 317, 306,
  0, 209, 204, 0, 198, 205, 317, 0, 317, 203, 210, 0, 0, 317, 312, 208, 0, 206, 210, 208, 0, 359,
  0, 303, 217, 201, 0, 0, 409, 405, 320, 0, 318]

theorem paths_eq : openPaths subDepth (top 411) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 411) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 47 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 48 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 65 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 99 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 100 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 103 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 105 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 107 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 109 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 114 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 116 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 118 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 122 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 123 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 125 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 126 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 127 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 131 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 132 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 134 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 135 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 136 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 139 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 140 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 141 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 143 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 144 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 145 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 149 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 152 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 153 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 154 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 157 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 159 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 161 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 163 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 171 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 181 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 185 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 187 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 191 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 195 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 200 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 201 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 203 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 204 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 205 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 209 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 213 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 217 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 219 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 221 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 223 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 228 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 230 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 232 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 237 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 247 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 256 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 258 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 411) :=
  covered_of_runs (top_valid 411) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part411
